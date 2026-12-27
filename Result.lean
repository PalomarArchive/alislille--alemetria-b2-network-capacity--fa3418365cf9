module
public import Capacity
public import Controls
public import Recovery

@[expose] public section

/-! The network theorem with all optimizers exposed. The first conjunct is
    uniform over schedules. The second uses just one repeated encoder pair. -/
namespace B2

theorem exact_multishot (n : ℕ) :
    (∀ (S : Schedule n) (C : Code n), ZeroError S C → C.card ≤ 2^n) ∧
    (∃ (e : Enc) (C : Code n), ZeroError (fun _ => e) C ∧ C.card = 2^n) :=
  ⟨fun S C h => upper S C h, relay, repetition n, lower n, repeat_card n⟩

theorem paper (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (attainable n) (2^n) ∧
    IsGreatest (stationary n) (2^n) ∧
    M n = 2^n ∧ Mfixed n = 2^n ∧
    Real.logb 2 (M n : ℝ) / (n : ℝ) = 1 ∧
    Real.logb 2 (Mfixed n : ℝ) / (n : ℝ) = 1 :=
  ⟨max_size n, max_fixed n, M_eq n, Mfixed_eq n, (theorem2 n hn).2, (theorem2_fixed n hn).2⟩

end B2
