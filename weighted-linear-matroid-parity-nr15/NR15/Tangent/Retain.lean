import NR15.Tangent.Record

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}

  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}
variable {u : NR15.Flag.Aux.Log} {Z : Set (Fin n)} {σ : Fin n → Fin m}

namespace Contract
variable (w₀ : Contract e x y A N B f g u Z σ)
include w₀

theorem aligns {i : Fin n} (m₀ : (i,a) ∈ nodes n x) (h : keeps u (i,a)) :
    Corresponds x y σ (i,a) (target x y u σ (i,a)) ∧
    ∀ j ∈ region x (i,a), Slice.scalar x a j.val = Slice.scalar y (depthAt x y u (i,a)) (σ j).val := by
  obtain ⟨k,d,v,c,y₀⟩ := selected w₀.start w₀.sound m₀ h
  obtain ⟨l,r⟩ := w₀.shape k d
  have t : i ∈ P k := v.symm ▸ Logbook.owner w₀.sound m₀
  have b₀ := w₀.gate.clear d
  have d₀ := (w₀.gate.pos d i t).trans_eq (y₀ _ t)
  obtain ⟨j,m,rfl⟩ : i ∈ e '' Q l := r.zone ▸ t
  obtain ⟨_,x₀⟩ := w₀.pass.start
  obtain ⟨_,x₁⟩ := w₀.pass.stop
  have z := Tangent.join w₀.start w₀.finish x₀.sound x₁.sound r (w₀.path d)
    (fun i l => w₀.bottom k d i (r.mem.mpr l)) c t (y₀ _ t)
  let b := above g j g.1 l
  have y₁ : Q l = Level.cell y b j :=
    w₀.finish.group x₁.sound.own x₁.sound.order r.right m (r.pin.fixed.mp c)
  have eq : depthAt x y u (e j,a) = b := by
    dsimp only [depthAt]
    rw [w₀.address,x₀.extent,x₁.extent]
    have y₂ := z.sizes z.owner
    have y₃ := z.deep j z.owner
    unfold b
    omega
  have eq₁ : target x y u σ (e j,a) = (j,b) := Prod.ext (w₀.back _) eq
  rw [eq₁,eq]
  constructor
  · apply w₀.pass.corresponds z m₀ d₀ w₀.back (v ▸ b₀)
    rw [← y₁]
    exact fun i w j q => w₀.board k d i (r.mem.mpr w) j (r.mem.mpr q)
  intro i e₀
  obtain ⟨t,q,rfl⟩ := (z.member i).mp e₀
  rw [w₀.back]
  exact z.copies q

theorem retained : Retained x y u σ Z := by
  constructor
  · intro i h
    obtain ⟨_,_,_,y⟩ := w₀.active h
    exact (congrArg (fun z : Fin n => u.1 z.val) y).trans (w₀.address _)
  · intro i r j t eq
    exact (w₀.active r).choose_spec.2.2.trans
      ((congrArg e eq).trans (w₀.active t).choose_spec.2.2.symm)
  · intro i h
    obtain ⟨k,u₀,t,v⟩ := w₀.active h
    have r := w₀.color k u₀ (σ i) (v ▸ t)
    simpa only [← v] using r
  · intro i h
    obtain ⟨k,u₀,t,_⟩ := w₀.active h
    exact Set.disjoint_left.mp (w₀.gate.clear u₀) t
  · rintro ⟨_,_⟩ m u
    exact (w₀.aligns m u).1
  rintro ⟨i,a⟩ m h ⟨j,b⟩ t d v
  have k := w₀.gate.suffix w₀.start w₀.sound m h d v
  exact ⟨k,(w₀.aligns t k).2⟩

end Contract

end NR15.Tangent
