import Direct8.V2.Stage1
import Direct8.V2.Sound0


/-!
# Version 2: the lists of the features of a family

The checker generates the scalars (integers, bounds, Taylor models) of the raw features of a family by three
nested runs over the exponents of three generators. `groupTags` generates the tags in the same order.
`gGroups_rel`: the generated list is, entry by entry, related to `start · γ^i η^j κ^k` of the tags, for every
relation that is compatible with the product.
-/

namespace Direct8.V2
open ThomsonCompact.Packed ThomsonCompact.Target Direct8

def ft0 : Ft := ⟨0, 0, 0, 0⟩

/-! ## The generic runs -/

section generic
variable {α : Type}

def gRunI (mul : α → α → α) (g : α) : ℕ → α → List α → List α
  | 0, _, rest => rest
  | n + 1, x, rest => x :: gRunI mul g n (mul x g) rest

def gRunJ (mul : α → α → α) (g h : α) : List ℕ → α → List α → List α
  | [], _, rest => rest
  | c :: cs, x, rest => gRunI mul g c x (gRunJ mul g h cs (mul x h) rest)

def gRunK (mul : α → α → α) (g h k : α) : List (List ℕ) → α → List α → List α
  | [], _, rest => rest
  | cs :: css, x, rest => gRunJ mul g h cs x (gRunK mul g h k css (mul x k) rest)

def gGroups (mul : α → α → α) (g h k : α) (st : List α) (d : α) : List Grp → List α
  | [] => []
  | gr :: grs => gRunK mul g h k gr.2 (st.getD gr.1 d) (gGroups mul g h k st d grs)

end generic

theorem runI_eq (g : Sc) : ∀ (n : ℕ) (x : Sc) (rest : List Sc), runI g n x rest = gRunI scMul g n x rest
  | 0, _, _ => rfl
  | n + 1, x, rest => by show x :: runI g n (scMul x g) rest = _; rw [runI_eq g n]; rfl

theorem runJ_eq (g h : Sc) : ∀ (cs : List ℕ) (x : Sc) (rest : List Sc), runJ g h cs x rest = gRunJ scMul g h cs x rest
  | [], _, _ => rfl
  | c :: cs, x, rest => by
    show runI g c x (runJ g h cs (scMul x h) rest) = _
    rw [runJ_eq g h cs, runI_eq]; rfl

theorem runK_eq (g h k : Sc) : ∀ (css : List (List ℕ)) (x : Sc) (rest : List Sc),
    runK g h k css x rest = gRunK scMul g h k css x rest
  | [], _, _ => rfl
  | cs :: css, x, rest => by
    show runJ g h cs x (runK g h k css (scMul x k) rest) = _
    rw [runK_eq g h k css, runJ_eq]; rfl

theorem groupsSc_eq (ge : Gen) : ∀ gs : List Grp, groupsSc ge gs = gGroups scMul ge.g ge.h ge.k ge.st (false, 0) gs
  | [] => rfl
  | gr :: grs => by
    show runK ge.g ge.h ge.k gr.2 (ge.st.getD gr.1 (false, 0)) (groupsSc ge grs) = _
    rw [groupsSc_eq ge grs, runK_eq]; rfl

theorem runIT_eq (c : Ctx) (g : TM) : ∀ (n : ℕ) (x : TM) (rest : List TM),
    runIT c g n x rest = gRunI (rmul c) g n x rest
  | 0, _, _ => rfl
  | n + 1, x, rest => by show x :: runIT c g n (rmul c x g) rest = _; rw [runIT_eq c g n]; rfl

theorem runJT_eq (c : Ctx) (g h : TM) : ∀ (cs : List ℕ) (x : TM) (rest : List TM),
    runJT c g h cs x rest = gRunJ (rmul c) g h cs x rest
  | [], _, _ => rfl
  | m :: ms, x, rest => by
    show runIT c g m x (runJT c g h ms (rmul c x h) rest) = _
    rw [runJT_eq c g h ms, runIT_eq]; rfl

theorem runKT_eq (c : Ctx) (g h k : TM) : ∀ (css : List (List ℕ)) (x : TM) (rest : List TM),
    runKT c g h k css x rest = gRunK (rmul c) g h k css x rest
  | [], _, _ => rfl
  | ms :: mss, x, rest => by
    show runJT c g h ms x (runKT c g h k mss (rmul c x k) rest) = _
    rw [runKT_eq c g h k mss, runJT_eq]; rfl

theorem groupsT_eq (c : Ctx) (ge : GenT) : ∀ gs : List Grp,
    groupsT c ge gs = gGroups (rmul c) ge.g ge.h ge.k ge.st zeroTM gs
  | [] => rfl
  | gr :: grs => by
    show runKT c ge.g ge.h ge.k gr.2 (ge.st.getD gr.1 zeroTM) (groupsT c ge grs) = _
    rw [groupsT_eq c ge grs, runKT_eq]; rfl

/-! ## The values of the tags -/

/-- `start · γ^i η^j κ^k` -/
def tagVal {β : Type} [CommMonoid β] (γ η κ : β) (st : ℕ → β) (f : Ft) : β :=
  st f.kind * γ ^ f.i * η ^ f.j * κ ^ f.k

section rel
variable {α β : Type} [CommMonoid β] (mul : α → α → α) (Rel : α → β → Prop)
  (hmul : ∀ x y a b, Rel x a → Rel y b → Rel (mul x y) (a * b))
  {g h k : α} {γ η κ : β} (hg : Rel g γ) (hh : Rel h η) (hk : Rel k κ) (stv : ℕ → β)

include hmul hg in
theorem gRunI_rel (kind j l : ℕ) : ∀ (n i : ℕ) (x : α) (rest : List α) (restT : List Ft),
    Rel x (tagVal γ η κ stv ⟨kind, i, j, l⟩) → List.Forall₂ Rel rest (restT.map (tagVal γ η κ stv)) →
    List.Forall₂ Rel (gRunI mul g n x rest) ((tagsI kind j l n i restT).map (tagVal γ η κ stv))
  | 0, _, _, _, _, _, hr => hr
  | n + 1, i, x, rest, restT, hx, hr => by
    show List.Forall₂ Rel (x :: gRunI mul g n (mul x g) rest)
      (tagVal γ η κ stv ⟨kind, i, j, l⟩ :: (tagsI kind j l n (i + 1) restT).map (tagVal γ η κ stv))
    refine List.Forall₂.cons hx (gRunI_rel kind j l n (i + 1) (mul x g) rest restT ?_ hr)
    have h1 := hmul x g _ _ hx hg
    have e : tagVal γ η κ stv ⟨kind, i + 1, j, l⟩ = tagVal γ η κ stv ⟨kind, i, j, l⟩ * γ := by
      simp only [tagVal, pow_succ, mul_assoc, mul_comm, mul_left_comm]
    rw [e]; exact h1

include hmul hg hh in
theorem gRunJ_rel (kind l : ℕ) : ∀ (cs : List ℕ) (j : ℕ) (x : α) (rest : List α) (restT : List Ft),
    Rel x (tagVal γ η κ stv ⟨kind, 0, j, l⟩) → List.Forall₂ Rel rest (restT.map (tagVal γ η κ stv)) →
    List.Forall₂ Rel (gRunJ mul g h cs x rest) ((tagsJ kind l cs j restT).map (tagVal γ η κ stv))
  | [], _, _, _, _, _, hr => hr
  | c :: cs, j, x, rest, restT, hx, hr => by
    show List.Forall₂ Rel (gRunI mul g c x (gRunJ mul g h cs (mul x h) rest))
      ((tagsI kind j l c 0 (tagsJ kind l cs (j + 1) restT)).map (tagVal γ η κ stv))
    refine gRunI_rel mul Rel hmul hg stv kind j l c 0 x _ _ hx
      (gRunJ_rel kind l cs (j + 1) (mul x h) rest restT ?_ hr)
    have h1 := hmul x h _ _ hx hh
    have e : tagVal γ η κ stv ⟨kind, 0, j + 1, l⟩ = tagVal γ η κ stv ⟨kind, 0, j, l⟩ * η := by
      simp only [tagVal, pow_succ, mul_assoc, mul_comm, mul_left_comm]
    rw [e]; exact h1

include hmul hg hh hk in
theorem gRunK_rel (kind : ℕ) : ∀ (css : List (List ℕ)) (l : ℕ) (x : α) (rest : List α) (restT : List Ft),
    Rel x (tagVal γ η κ stv ⟨kind, 0, 0, l⟩) → List.Forall₂ Rel rest (restT.map (tagVal γ η κ stv)) →
    List.Forall₂ Rel (gRunK mul g h k css x rest) ((tagsK kind css l restT).map (tagVal γ η κ stv))
  | [], _, _, _, _, _, hr => hr
  | cs :: css, l, x, rest, restT, hx, hr => by
    show List.Forall₂ Rel (gRunJ mul g h cs x (gRunK mul g h k css (mul x k) rest))
      ((tagsJ kind l cs 0 (tagsK kind css (l + 1) restT)).map (tagVal γ η κ stv))
    refine gRunJ_rel mul Rel hmul hg hh stv kind l cs 0 x _ _ hx
      (gRunK_rel kind css (l + 1) (mul x k) rest restT ?_ hr)
    have h1 := hmul x k _ _ hx hk
    have e : tagVal γ η κ stv ⟨kind, 0, 0, l + 1⟩ = tagVal γ η κ stv ⟨kind, 0, 0, l⟩ * κ := by
      simp only [tagVal, pow_succ, mul_assoc, mul_comm, mul_left_comm]
    rw [e]; exact h1

include hmul hg hh hk in
/-- **The generated list of a family is related to the values of its tags.** -/
theorem gGroups_rel (st : List α) (d : α) : ∀ gs : List Grp, (∀ gr ∈ gs, Rel (st.getD gr.1 d) (stv gr.1)) →
    List.Forall₂ Rel (gGroups mul g h k st d gs) ((groupTags gs).map (tagVal γ η κ stv))
  | [], _ => List.Forall₂.nil
  | gr :: grs, hst => by
    show List.Forall₂ Rel (gRunK mul g h k gr.2 (st.getD gr.1 d) (gGroups mul g h k st d grs))
      ((tagsK gr.1 gr.2 0 (groupTags grs)).map (tagVal γ η κ stv))
    refine gRunK_rel mul Rel hmul hg hh hk stv gr.1 gr.2 0 _ _ _ ?_
      (gGroups_rel st d grs (fun gr' hgr' => hst gr' (List.mem_cons_of_mem _ hgr')))
    have := hst gr (List.mem_cons_self)
    simpa [tagVal] using this

end rel

/-! ## The kinds of the tags -/

theorem mem_tagsI {kind j l : ℕ} : ∀ (n i : ℕ) (rest : List Ft) (f : Ft),
    f ∈ tagsI kind j l n i rest → f.kind = kind ∨ f ∈ rest
  | 0, _, _, _, hf => Or.inr hf
  | n + 1, i, rest, f, hf => by
    have hf' : f ∈ (⟨kind, i, j, l⟩ : Ft) :: tagsI kind j l n (i + 1) rest := hf
    rcases List.mem_cons.mp hf' with rfl | h
    · exact Or.inl rfl
    · exact mem_tagsI n (i + 1) rest f h

theorem mem_tagsJ {kind l : ℕ} : ∀ (cs : List ℕ) (j : ℕ) (rest : List Ft) (f : Ft),
    f ∈ tagsJ kind l cs j rest → f.kind = kind ∨ f ∈ rest
  | [], _, _, _, hf => Or.inr hf
  | c :: cs, j, rest, f, hf => by
    have hf' : f ∈ tagsI kind j l c 0 (tagsJ kind l cs (j + 1) rest) := hf
    rcases mem_tagsI c 0 _ f hf' with h | h
    · exact Or.inl h
    · exact mem_tagsJ cs (j + 1) rest f h

theorem mem_tagsK {kind : ℕ} : ∀ (css : List (List ℕ)) (l : ℕ) (rest : List Ft) (f : Ft),
    f ∈ tagsK kind css l rest → f.kind = kind ∨ f ∈ rest
  | [], _, _, _, hf => Or.inr hf
  | cs :: css, l, rest, f, hf => by
    have hf' : f ∈ tagsJ kind l cs 0 (tagsK kind css (l + 1) rest) := hf
    rcases mem_tagsJ cs 0 _ f hf' with h | h
    · exact Or.inl h
    · exact mem_tagsK css (l + 1) rest f h

theorem mem_groupTags : ∀ (gs : List Grp) (f : Ft), f ∈ groupTags gs → ∃ gr ∈ gs, f.kind = gr.1
  | [], _, hf => by simp [groupTags] at hf
  | gr :: grs, f, hf => by
    have hf' : f ∈ tagsK gr.1 gr.2 0 (groupTags grs) := hf
    rcases mem_tagsK gr.2 0 _ f hf' with h | h
    · exact ⟨gr, List.mem_cons_self, h⟩
    · obtain ⟨gr', h1, h2⟩ := mem_groupTags grs f h
      exact ⟨gr', List.mem_cons_of_mem _ h1, h2⟩

theorem kindsOk_mem {par : Bool} : ∀ (gs : List Grp), kindsOk par gs = true → ∀ gr ∈ gs,
    if par = true then 4 ≤ gr.1 ∧ gr.1 ≤ 5 else gr.1 ≤ 3
  | [], _, _, h => by simp at h
  | g :: gs, hk, gr, hgr => by
    have hk' : (cond par (Nat.ble 4 g.1 && Nat.ble g.1 5) (Nat.ble g.1 3) && kindsOk par gs) = true := hk
    rw [Bool.and_eq_true] at hk'
    rcases List.mem_cons.mp hgr with rfl | h
    · cases par
      · simpa [Nat.ble_eq] using hk'.1
      · simpa [Nat.ble_eq] using hk'.1
    · exact kindsOk_mem gs hk'.2 gr h

/-! ## The integer scalars -/

theorem runIZ_append (γ : ℤ) : ∀ (n : ℕ) (z : ℤ) (L : List ℤ), runIZ γ n z ++ L = gRunI (· * ·) γ n z L
  | 0, _, _ => rfl
  | n + 1, z, L => by
    show z :: (runIZ γ n (z * γ) ++ L) = z :: gRunI (· * ·) γ n (z * γ) L
    rw [runIZ_append γ n]

theorem runJZ_append (γ η : ℤ) : ∀ (cs : List ℕ) (z : ℤ) (L : List ℤ),
    runJZ γ η cs z ++ L = gRunJ (· * ·) γ η cs z L
  | [], _, _ => rfl
  | c :: cs, z, L => by
    show (runIZ γ c z ++ runJZ γ η cs (z * η)) ++ L = gRunI (· * ·) γ c z (gRunJ (· * ·) γ η cs (z * η) L)
    rw [List.append_assoc, runJZ_append γ η cs, runIZ_append]

theorem runKZ_append (γ η κ : ℤ) : ∀ (css : List (List ℕ)) (z : ℤ) (L : List ℤ),
    runKZ γ η κ css z ++ L = gRunK (· * ·) γ η κ css z L
  | [], _, _ => rfl
  | cs :: css, z, L => by
    show (runJZ γ η cs z ++ runKZ γ η κ css (z * κ)) ++ L =
      gRunJ (· * ·) γ η cs z (gRunK (· * ·) γ η κ css (z * κ) L)
    rw [List.append_assoc, runKZ_append γ η κ css, runJZ_append]

theorem groupsZ_eq (γ η κ : ℤ) (st : List ℤ) : ∀ gs : List Grp,
    groupsZ γ η κ st gs = gGroups (· * ·) γ η κ st 0 gs
  | [] => rfl
  | gr :: grs => by
    show runKZ γ η κ gr.2 (st.getD gr.1 0) ++ groupsZ γ η κ st grs = _
    rw [groupsZ_eq γ η κ st grs, runKZ_append]; rfl

/-- the integer scalars of a family are the values of its tags -/
theorem groupsZ_tags (γ η κ : ℤ) (st : List ℤ) (gs : List Grp) :
    groupsZ γ η κ st gs = (groupTags gs).map (tagVal γ η κ (fun kind => st.getD kind 0)) := by
  rw [groupsZ_eq]
  have h := gGroups_rel (α := ℤ) (β := ℤ) (· * ·) Eq (fun x y a b hx hy => by rw [hx, hy])
    (g := γ) (h := η) (k := κ) rfl rfl rfl (fun kind => st.getD kind 0) st 0 gs (fun _ _ => rfl)
  rw [List.forall₂_eq_eq_eq] at h
  exact h

/-- the number of the rows of a family -/
theorem length_groupTags (gs : List Grp) : (groupTags gs).length = cntG gs := by
  have h := congrArg List.length (groupsZ_tags 1 1 1 [] gs)
  rw [List.length_map] at h
  rw [← h]
  clear h
  induction gs with
  | nil => rfl
  | cons gr grs ih =>
    show (runKZ 1 1 1 gr.2 _ ++ groupsZ 1 1 1 [] grs).length = _
    rw [List.length_append, length_runKZ, ih]
    simp [cntG]

/-! ## The bounds -/

/-- the scalars of nonnegative generators -/
theorem groupsSc_nonneg (g h k : ℕ) (st : List ℕ) (gs : List Grp) :
    groupsSc ⟨(false, g), (false, h), (false, k), st.map (fun x => (false, x))⟩ gs =
      (groupTags gs).map (fun f => (false, tagVal g h k (fun kind => st.getD kind 0) f)) := by
  rw [groupsSc_eq]
  have h1 := gGroups_rel (α := Sc) (β := ℕ) scMul (fun s z => s = (false, z))
    (fun x y a b hx hy => by rw [hx, hy]; rfl)
    (g := (false, g)) (h := (false, h)) (k := (false, k)) rfl rfl rfl (fun kind => st.getD kind 0)
    (st.map (fun x => (false, x))) (false, 0) gs (fun gr _ => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases st[gr.1]? <;> rfl)
  have h2 := List.forall₂_map_right_iff.mp h1
  have h3 : List.Forall₂ Eq (gGroups scMul (false, g) (false, h) (false, k) (st.map (fun x => (false, x))) (false, 0) gs)
      ((groupTags gs).map (fun f => (false, tagVal g h k (fun kind => st.getD kind 0) f))) :=
    List.forall₂_map_right_iff.mpr h2
  rw [List.forall₂_eq_eq_eq] at h3
  exact h3

/-- monotonicity of the values of a tag -/
theorem natAbs_tagVal_le {γ η κ : ℤ} {st : ℕ → ℤ} {g h k : ℕ} {sb : ℕ → ℕ} (hg : γ.natAbs ≤ g) (hh : η.natAbs ≤ h)
    (hk : κ.natAbs ≤ k) (f : Ft) (hs : (st f.kind).natAbs ≤ sb f.kind) :
    (tagVal γ η κ st f).natAbs ≤ tagVal g h k sb f := by
  unfold tagVal
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs (Nat.pow_le_pow_left hg _)) (Nat.pow_le_pow_left hh _))
    (Nat.pow_le_pow_left hk _)

end Direct8.V2
