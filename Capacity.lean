module
public import Repetition
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! Formula (4), theorem 2 and corollary 1. The suprema are attained
    (see max_size and max_fixed); rates are asserted only for n > 0. -/
namespace B2
open Filter Topology

noncomputable def M (n : ℕ) : ℕ := sSup (attainable n)
noncomputable def Mfixed (n : ℕ) : ℕ := sSup (stationary n)
noncomputable def rate (n m : ℕ) : ℝ := Real.logb 2 (m : ℝ) / (n : ℝ)
noncomputable def capacity (n : ℕ) : ℝ := rate n (M n)
noncomputable def capacityFixed (n : ℕ) : ℝ := rate n (Mfixed n)

theorem M_eq (n : ℕ) : M n = 2^n := (max_size n).csSup_eq
theorem Mfixed_eq (n : ℕ) : Mfixed n = 2^n := (max_fixed n).csSup_eq

theorem rate_pow (n : ℕ) (hn : 1 ≤ n) : rate n (2^n) = 1 := by
  unfold rate
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

theorem theorem2 (n : ℕ) (hn : 1 ≤ n) : M n = 2^n ∧ capacity n = 1 := by
  refine ⟨M_eq n, ?_⟩
  rw [capacity, M_eq, rate_pow n hn]

theorem theorem2_fixed (n : ℕ) (hn : 1 ≤ n) :
    Mfixed n = 2^n ∧ capacityFixed n = 1 := by
  refine ⟨Mfixed_eq n, ?_⟩
  rw [capacityFixed, Mfixed_eq, rate_pow n hn]

theorem no_gain (n : ℕ) (hn : 1 ≤ n) : capacity n = capacity 1 ∧ capacity 1 = 1 :=
  ⟨(theorem2 n hn).2.trans (theorem2 1 le_rfl).2.symm,(theorem2 1 le_rfl).2⟩

theorem corollary1 : Tendsto capacity atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop 1).mono fun n hn => (theorem2 n hn).2.symm

theorem limit_fixed : Tendsto capacityFixed atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop 1).mono fun n hn => (theorem2_fixed n hn).2.symm

end B2
