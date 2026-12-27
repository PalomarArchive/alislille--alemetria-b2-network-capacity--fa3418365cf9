module
public import Product

@[expose] public section

/-! §7. A decoder is defined exactly on reachable descriptions, so the
    result also covers an empty state type or an empty result type. -/
namespace B2
variable {W D R : Type}

def Reach (Γ : W → Set D) := {d : D // ∃ w, d ∈ Γ w}
def Recover (Γ : W → Set D) (F : W → R) : Prop :=
  ∃ h : Reach Γ → R, ∀ (w : W) (d : D) (hd : d ∈ Γ w), h ⟨d, w, hd⟩ = F w

theorem proposition1 (Γ : W → Set D) (F : W → R) :
    Recover Γ F ↔ ∀ w v, F w ≠ F v → Disjoint (Γ w) (Γ v) := by
  classical
  constructor
  · rintro ⟨h,hh⟩ w v hne
    apply Set.disjoint_left.mpr
    intro d hw hv
    exact hne ((hh w d hw).symm.trans (hh v d hv))
  · intro sep
    let pick : Reach Γ → W := fun d => Classical.choose d.property
    refine ⟨fun d => F (pick d), ?_⟩
    intro w d hd
    let t : Reach Γ := ⟨d,w,hd⟩
    have hmem : d ∈ Γ (pick t) := Classical.choose_spec t.property
    by_contra hne
    exact Set.disjoint_left.mp (sep (pick t) w hne) hmem hd

theorem deterministic (m : W → D) (F : W → R) :
    (∃ h : Set.range m → R, ∀ w, h ⟨m w,w,rfl⟩ = F w) ↔
      ∀ w v, m w = m v → F w = F v := by
  constructor
  · rintro ⟨h,hh⟩ w v hm
    have he : (⟨m w,w,rfl⟩ : Set.range m) = ⟨m v,v,rfl⟩ := Subtype.ext hm
    exact (hh w).symm.trans ((congrArg h he).trans (hh v))
  · intro hf
    refine ⟨fun d => F (Classical.choose d.property), ?_⟩
    exact fun w => hf _ _ (Classical.choose_spec (show ∃ v, m v = m w from ⟨w,rfl⟩))

theorem network_recovery {n : ℕ} (S : Schedule n) (C : Code n) :
    Recover (fun u : ↥C => Multi S u.val) (fun u => u.val) ↔ ZeroError S C := by
  rw [proposition1]
  constructor
  · exact fun h u hu v hv hne => h ⟨u,hu⟩ ⟨v,hv⟩ hne
  · exact fun h u v hne => h _ u.property _ v.property hne

/-- Integer percentages; group size 100 makes this exact. -/
theorem missing_bounds (x y : ℕ) (hx : x ≤ 10) (hy : y ≤ 15) :
    65 ≤ 65+x ∧ 65+x ≤ 75 ∧ 40 ≤ 40+y ∧ 40+y ≤ 55 ∧
    10 ≤ (65+x)-(40+y) ∧ (40+y) < (65+x) := by omega

abbrev Completion := Fin 11 × Fin 16
def percentGap (w : Completion) : ℕ := (65+w.1.val)-(40+w.2.val)
def sameData (_ : Completion) : Set Unit := {()}

theorem gapSign_recoverable :
    Recover sameData (fun w => 0 < percentGap w) := by
  refine ⟨fun _ => True, ?_⟩
  intro w _ _
  apply propext
  have hw := w.2.isLt
  simp only [true_iff, percentGap]
  omega

theorem gap_not_recoverable : ¬ Recover sameData percentGap := by
  intro h
  have he := (proposition1 ..).mp h (0,15) (10,0) (by decide)
  exact Set.disjoint_left.mp he (show () ∈ sameData (0,15) by simp [sameData])
    (by simp [sameData])

end B2
