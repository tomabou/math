import NR53.PreimageNames
import NR53.TapeCost

/-! Coverage and exact length imply distinct identifiers without sorting or comparing supports. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Terminal
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {n i j : ℕ}
    {ι : Type*} {U : ι → ℝ}

def Addresses (b : Ids) (P : Finset (Fin n)) := Names b (fun i : ↥P => i.val.val)

variable {P : Finset (Fin n)} {b : Ids}

theorem Addresses.of_lists {f : Mem Bool} (v : Lists f n b)
    (h : ∀ i : Fin n, f i.val = true ↔ i ∈ P) : Addresses b P := by
  let g := fun i : Fin b.1 => (⟨b.2 i.val,(v.valid _ i.isLt).1⟩ : Fin n)
  let e := fun i => (⟨g i,(h _).mp (v.valid _ i.isLt).2⟩ : ↥P)
  have bij : Function.Bijective e := by
    constructor
    · intro i j u
      exact Fin.ext (v.inject _ i.isLt _ j.isLt (congrArg (fun x => x.val.val) u))
    · intro x
      obtain ⟨i,a,m⟩ := v.all _ x.val.isLt ((h _).mpr x.property)
      exact ⟨⟨i,a⟩,Subtype.ext (Fin.ext m)⟩
  exact ⟨Equiv.ofBijective e bij,fun _ => rfl⟩

theorem Addresses.of_all (len : b.1 = P.card)
    (h : ∀ x ∈ P, ∃ i < b.1, b.2 i = x.val) : Addresses b P := by
  have g (x : ↥P) : ∃ i : Fin b.1, b.2 i.val = x.val.val := by
    obtain ⟨i,m,u⟩ := h _ x.property
    exact ⟨⟨i,m⟩,u⟩
  choose e m using g
  have inj : Function.Injective e := by
    intro x y a
    exact Subtype.ext (Fin.ext (by rw [← m,← m,a]))
  have bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨inj,by simp [len]⟩
  let u := Equiv.ofBijective e bij
  exact ⟨u.symm,fun i => (m (u.symm i)).symm.trans (congrArg (fun i => b.2 i.val)
    (u.apply_symm_apply i))⟩

theorem Addresses.length (h : Addresses b P) : b.1 = P.card := by
  simpa using Names.count h

theorem Addresses.member (h : Addresses b P) {x : Fin n} (m : x ∈ P) :
    ∃ i < b.1, b.2 i = x.val := Names.member h ⟨x,m⟩

theorem Addresses.mask (h : Addresses b P) (x : Fin n) :
    Tape.mark id b x.val = true ↔ x ∈ P := by
  rw [Tape.mark_iff]
  refine ⟨?_,h.member⟩
  rintro ⟨i,m,e⟩
  obtain ⟨y,s⟩ := Names.get h i m
  have a : y.val = x := Fin.ext (s.trans e)
  exact a ▸ y.property

theorem Addresses.indexed (h : Addresses b P) :
    Lists (Tape.mark id b) n b := by
  constructor
  · intro i l
    obtain ⟨x,e⟩ := Names.get h i l
    change x.val.val = _ at e
    rw [← e]
    exact ⟨x.val.isLt,(h.mask x.val).mpr x.property⟩
  · intro i _ e
    exact (Tape.mark_iff _ _ _).mp e
  · intro i l j q e
    obtain ⟨a,f⟩ := h
    exact congrArg Fin.val (a.injective (show a ⟨i,l⟩ = a ⟨j,q⟩ from Subtype.ext
      (Fin.ext ((f ⟨i,l⟩).trans (e.trans (f ⟨j,q⟩).symm)))))

def single (x : ℕ) : Ids := (1,fun _ => x)

theorem single_ok (x : Fin n) : Addresses (single x.val) {x} :=
  Addresses.of_all (by simp [single]) (by simp [single])

end NR53.Terminal
