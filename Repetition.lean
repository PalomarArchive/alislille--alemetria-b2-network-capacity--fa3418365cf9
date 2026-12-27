module
public import Product

@[expose] public section
/-! §5. Explicit majority decoder and a code attaining the bound. -/
namespace B2

def majority (x : Triple) : Bit :=
  decide (2 ≤ x.1.toNat + x.2.1.toNat + x.2.2.toNat)
def rep (b : Bit) : X := (false,b,b,b)
def relay : Enc := (fun _ => false, fun x => (majority x, false))

theorem majority_ok : ∀ (b : Bit) (v : X), d4 (rep b) v ≤ 1 → majority v.2 = b := by
  decide

theorem rep_out (b : Bit) (t : Y) :
    t ∈ Out relay (rep b) ↔ t = (false,b,false) := by
  constructor
  · rintro ⟨v,h,rfl⟩
    change (false, majority v.2, false) = (false,b,false)
    rw [majority_ok b v h]
  · rintro rfl
    have h := live relay (rep b)
    cases b <;> exact h

theorem rep_pair : Adj relay (rep false) (rep true) := by
  apply Set.disjoint_left.mpr
  intro t ht h'
  rw [rep_out] at ht h'
  simp [ht] at h'

variable {n : ℕ}
def repeatEncode (w : Fin n → Bit) : Block n := fun j => rep (w j)
def decode (t : Output n) : Fin n → Bit := fun j => (t j).2.1
def fixed (n : ℕ) (e : Enc) : Schedule n := fun _ => e
def repetition (n : ℕ) : Code n := Finset.univ.image (repeatEncode (n := n))

theorem decode_ok (w : Fin n → Bit) (t : Output n)
    (ht : t ∈ Multi (fixed n relay) (repeatEncode w)) : decode t = w := by
  funext j
  have hj := (rep_out (w j) (t j)).mp ((formula2 ..).mp ht j)
  simp [decode,hj]

theorem repeat_inj (n : ℕ) : Function.Injective (repeatEncode (n := n)) := by
  intro u v hu
  funext j
  exact congrArg (fun w : X => w.2.1) (congrFun hu j)

theorem repeat_card (n : ℕ) : (repetition n).card = 2^n := by
  rw [repetition, Finset.card_image_of_injective _ (repeat_inj n), Finset.card_univ]
  simp [Bit]

theorem lower (n : ℕ) : ZeroError (fixed n relay) (repetition n) := by
  intro u hu v hv hne
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
  apply Set.disjoint_left.mpr
  intro t hw hz
  exact hne (congrArg repeatEncode ((decode_ok w t hw).symm.trans (decode_ok z t hz)))

def attainable (n : ℕ) : Set ℕ :=
  {m | ∃ (S : Schedule n) (C : Code n), ZeroError S C ∧ C.card = m}
def stationary (n : ℕ) : Set ℕ :=
  {m | ∃ (e : Enc) (C : Code n), ZeroError (fixed n e) C ∧ C.card = m}

theorem max_size (n : ℕ) : IsGreatest (attainable n) (2^n) := by
  refine ⟨⟨fixed n relay,repetition n,lower n,repeat_card n⟩, ?_⟩
  rintro m ⟨S,C,hC,rfl⟩
  exact upper S C hC

theorem max_fixed (n : ℕ) : IsGreatest (stationary n) (2^n) := by
  refine ⟨⟨relay,repetition n,lower n,repeat_card n⟩, ?_⟩
  rintro m ⟨e,C,hC,rfl⟩
  exact upper (fixed n e) C hC

end B2
