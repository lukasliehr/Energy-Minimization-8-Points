import ThomsonNegative.Structure.Packed.IdentityKernel


/-! `allBelow n p = true` gives `p k = true` for every `k < n`. Init only, so that the kernel modules (which do
not load Mathlib) can derive single checks from one combined `decide +kernel` (added for the speed-up,
2026-12-13: the kernel caches values shared by the checks of one declaration, not across declarations). -/

namespace ThomsonNegative.Structure.Exact

theorem allBelow_at : ∀ (n : Nat) (p : Nat → Bool), allBelow n p = true → ∀ k, k < n → p k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, p, h, k, hk => by
    have h' : (allBelow n p && p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | hk
    · exact allBelow_at n p h'.1 k hk
    · rw [hk]; exact h'.2

end ThomsonNegative.Structure.Exact
