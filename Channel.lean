module
public import Cube

@[expose] public section
/-! §§2–4: the adversary acts on the inputs, *before* the two encoders. -/
namespace B2

def transmit (e : Enc) (v : X) : Y := (e.1 v.1, e.2 v.2)
def Out (e : Enc) (u : X) : Set Y :=
  {t | ∃ v, d4 u v ≤ 1 ∧ transmit e v = t}
def Adj (e : Enc) (u v : X) : Prop := Disjoint (Out e u) (Out e v)
def Proper {K : Type} (e : Enc) (c : X → K) : Prop :=
  ∀ u v, Adj e u v → c u ≠ c v
def Bipartite (e : Enc) : Prop := ∃ c : X → Bit, Proper e c

theorem bool_alt {a b : Bit} (h : b ≠ a) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem one_error (a b : Bit) (x y : Triple) :
    d4 (a,x) (b,y) ≤ 1 ↔ (b = a ∧ y ∈ B x) ∨ (b = !a ∧ y = x) := by
  by_cases h : b = a
  · subst b
    simp [d4, delta, mem_B]
  · have h' := bool_alt h
    subst b
    simp [d4, delta]
    rw [eq_comm (a := y), ← d3_zero]
    omega

/-- Formula (1). Also gives (8) when e.1 = id. -/
theorem formula1 (e : Enc) (a : Bit) (x : Triple) (t : Y) :
    t ∈ Out e (a,x) ↔
      (t.1 = e.1 a ∧ t.2 ∈ H e.2 x) ∨ t = (e.1 (!a), e.2 x) := by
  constructor
  · rintro ⟨⟨b,y⟩,h,rfl⟩
    rcases (one_error a b x y).mp h with ⟨rfl,hy⟩ | ⟨hb,hy⟩
    · exact Or.inl ⟨rfl, Finset.mem_image_of_mem e.2 hy⟩
    · subst b y
      exact Or.inr rfl
  · rintro (⟨hf,hg⟩ | rfl)
    · obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hg
      exact ⟨(a,z),(one_error ..).mpr (.inl ⟨rfl,hz⟩), Prod.ext hf.symm h⟩
    · exact ⟨(!a,x),(one_error ..).mpr (.inr ⟨rfl,rfl⟩),rfl⟩

theorem left_out (e : Enc) (a : Bit) {x : Triple} {z : Pair} (hz : z ∈ H e.2 x) :
    (e.1 a,z) ∈ Out e (a,x) := (formula1 ..).mpr (.inl ⟨rfl,hz⟩)
theorem flip_out (e : Enc) (a : Bit) (x : Triple) :
    (e.1 (!a),e.2 x) ∈ Out e (a,x) := (formula1 ..).mpr (.inr rfl)
theorem live (e : Enc) (u : X) : transmit e u ∈ Out e u :=
  left_out e u.1 (center_image e.2 u.2)
theorem out_image {e : Enc} {a : Bit} {x : Triple} {t : Y} (ht : t ∈ Out e (a,x)) :
    t.2 ∈ H e.2 x := by
  rcases (formula1 ..).mp ht with ⟨_,h⟩ | rfl
  · exact h
  · exact center_image e.2 x
theorem adj_symm {e : Enc} {u v : X} (h : Adj e u v) : Adj e v u := Disjoint.symm h
theorem adj_irrefl (e : Enc) (u : X) : ¬ Adj e u u :=
  fun h => Set.disjoint_left.mp h (live e u) (live e u)

/-- (9) also holds for constant first encoders. -/
theorem same_iff (e : Enc) (a : Bit) (x y : Triple) :
    Adj e (a,x) (a,y) ↔ Disjoint (H e.2 x) (H e.2 y) := by
  constructor
  · exact fun h => Finset.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp h (left_out e a hx) (left_out e a hy)
  · exact fun h => Set.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp h (out_image hx) (out_image hy)

theorem cross_nec {e : Enc} {a : Bit} {x y : Triple} (h : Adj e (a,x) (!a,y)) :
    e.2 y ∉ H e.2 x ∧ e.2 x ∉ H e.2 y := by
  constructor
  · intro hy
    have h' := flip_out e (!a) y
    rw [Bool.not_not] at h'
    exact Set.disjoint_left.mp h (left_out e a hy) h'
  · exact fun hx => Set.disjoint_left.mp h (flip_out e a x) (left_out e (!a) hx)

/-- (10) with no renaming convention required. -/
theorem cross_iff (e : Enc) (hf : Function.Injective e.1) (a : Bit) (x y : Triple) :
    Adj e (a,x) (!a,y) ↔ e.2 y ∉ H e.2 x ∧ e.2 x ∉ H e.2 y := by
  refine ⟨cross_nec, ?_⟩
  rintro ⟨h₁,h₂⟩
  apply Set.disjoint_left.mpr
  intro t ht ht'
  rcases (formula1 ..).mp ht with ⟨ha,hx⟩ | he <;>
    rcases (formula1 ..).mp ht' with ⟨hb,hy⟩ | he'
  · have := hf (ha.symm.trans hb)
    simp at this
  · subst t
    exact h₁ hx
  · subst t
    exact h₂ hy
  · rw [Bool.not_not] at he'
    have := hf (congrArg Prod.fst (he.symm.trans he'))
    simp at this

theorem first_bijective (f : Bit → Bit) (h : f false ≠ f true) :
    Function.Bijective f := by
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, rfl⟩
  intro a b hab
  cases a <;> cases b <;> first | rfl | exact (h hab).elim | exact (h hab.symm).elim

theorem constant_color (e : Enc) (hf : e.1 false = e.1 true) :
    Proper e (fun u => u.2.1) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hfab : e.1 a = e.1 b := by cases a <;> cases b <;> simp [hf]
  have d : Disjoint (H e.2 x) (H e.2 y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have ht := left_out e a hz
    rw [hfab] at ht
    exact Set.disjoint_left.mp h ht (left_out e b hw)
  have he := image_disjoint d
  subst y
  simp [anti]

/-- A single cross-membership suffices to make the inputs confusable. -/
theorem touch {e : Enc} {a b : Bit} {x y : Triple} (hy : e.2 y ∈ H e.2 x) :
    ¬ Adj e (a,x) (b,y) := by
  intro h
  by_cases hba : b = a
  · subst b
    exact Finset.disjoint_left.mp ((same_iff ..).mp h) hy (center_image e.2 y)
  · rw [bool_alt hba] at h
    exact (cross_nec h).1 hy

end B2
