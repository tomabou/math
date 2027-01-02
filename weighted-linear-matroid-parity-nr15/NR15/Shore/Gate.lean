import NR15.Cone.Bring
import NR15.Jetty.Chart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shore



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
variable {a₁ : Layout p T m}
  {C : Matrix (Fin n) (Fin n) F}


open NR15.Tangent NR15.Wade NR15.Root.High.Logbook
open NR15.Cone
set_option maxHeartbeats 1500000

structure Gate (e : Fin m ↪ Fin n) (f g : Replace.Packet F) (U : Set (Fin n))
    (low : Fin n → ℤ) (high : Fin m → ℤ) : Prop where
  size : f.1 = g.1
  zone : ∀ k < f.1, Old.area n f k = e '' Old.area m g k
  run : ∀ k < f.1, Disjoint (Old.area n f k) U → Course e f g k k
  fees : ∀ k < f.1, ∀ i, e i ∈ Old.area n f k → e i ∉ U → low (e i) = high i

def Record (e : Fin m ↪ Fin n) (f : Replace.Packet F) (U : Set (Fin n))
    (low : Fin n → ℤ) (φ : Fin m → Prop) (y : Package F) :=
  let x := Branched.start (convert y).1 0
  Gate e f y.1.tape U low (leafValues m (convert y).2.1) ∧
  Pine.FullRecord m y.1.tape (currentPin m x) (piles m x) ∧
  Pine.Separate m y.1.tape φ

theorem align (v : Cone.Maps e f g) : Jetty.Chart e f g 0 := by
  refine ⟨fun _ _ => rfl,by rw [zero_add,v.size],?_,?_,?_,?_⟩
  · intro k b
    rw [zero_add];exact v.zone (b.trans_eq v.size)
  · intro k b
    rw [zero_add]
    have q := b.trans_eq v.size
    obtain ⟨i,u,t⟩ := v.valid.named k q
    obtain ⟨i,rfl⟩ := v.full k q u
    exact ⟨i,t,v.slots.pin k q i t⟩
  · intro k b
    rw [zero_add]
    exact (v.slots.time _ (b.trans_eq v.size)).symm
  intro k b i
  rw [zero_add]
  exact (v.slots.row _ (b.trans_eq v.size) i).symm

theorem earlier (p : Coupled n f t b₀ b₁) (v : Course e t g b₁ o)
    (a : (Old.area n f b₀).Nonempty) : Course e f g b₀ o := by
  have z := p.area.trans v.zone
  obtain ⟨j,u⟩ := a
  have m (i) (h : i ∈ Old.area m g o) : e i ∈ Old.area n f b₀ := by
    rw [z];exact ⟨i,h,rfl⟩
  have y := p.data j u
  refine ⟨p.left,v.right,z,fun i h => (p.count _ (m _ h)).trans (v.count i h),?_,?_,?_⟩
  · have Y : (f.2.1.2 b₀).1 = (t.2.1.2 b₁).1 := congrArg (fun r : Entry F => r.1) y
    rw [Y];exact v.pin
  · exact (congrArg (fun r => r.2.1) y).trans v.steps
  exact fun i h => (congrArg (fun r => r.2.2) (p.data _ (m _ h))).trans (v.col i h)


end NR15.Shore
