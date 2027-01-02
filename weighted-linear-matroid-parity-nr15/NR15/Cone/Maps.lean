import NR15.Pine.Tile
import NR15.Cedar.Crop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {J K : Selection p}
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

structure Maps (e : Fin m ↪ Fin n) (f g : Replace.Packet F) : Prop where
  slots : Crop.Slots e (orderTag n f) (orderTag m g)
  full : ∀ k < f.1, Old.area n f k ⊆ Set.range e
  valid : Legal n f

namespace Maps
variable (w : Maps e f g)
include w

theorem size : g.1 = f.1 := w.slots.length

theorem zone (p : o < f.1) :
    Old.area n f o = e '' Old.area m g o := by
  ext i
  constructor
  · intro q
    obtain ⟨j,rfl⟩ := w.full _ p q
    exact ⟨j,(w.slots.zone _ p j).mpr q,rfl⟩
  rintro ⟨j,s,rfl⟩
  exact (w.slots.zone _ p j).mp s

theorem live : Legal m g := by
  constructor
  · intro k e₁
    have t := e₁.trans_eq w.size
    exact lt_of_lt_of_eq (w.valid.pos k t) (w.slots.time _ t).symm
  intro k e₁
  have t := e₁.trans_eq w.size
  obtain ⟨i,m,o⟩ := w.valid.named k t
  obtain ⟨j,rfl⟩ := w.full k t m
  exact ⟨j,(w.slots.zone _ t j).mpr m,w.slots.pin _ t j o⟩

theorem shape (s : Sorted n f) : Pine.Shape m g := by
  refine ⟨?_,w.live.named⟩
  intro k l a d i p q j c
  have t := d.trans_eq w.size
  have v := w.slots.zone k (a.trans_lt t)
  have u := w.slots.zone l t
  exact (u _).mpr (s.nested (Nat.zero_le _) a t ((v _).mp p) ((u _).mp q) ((v _).mp c))

theorem prior [NeZero n] (s : Sorted n f) (p : StrictMonoOn e Z) : Pine.Earlier m g Z g.1 := by
  intro t k l v a b d s₀ q
  have v₀ := v.trans_eq w.size
  have h (j) (c : j < t) := w.zone (c.trans_le v₀)
  have lift (j) (u : Cedar.Top m g t j) : Cedar.Top n f t j := by
    refine ⟨u.bound,?_⟩
    intro i e' b'
    rw [h _ u.bound,h _ b']
    exact Set.disjoint_image_of_injective e.injective (u.end_at _ e' b')
  have y : Pine.Earlier n f Set.univ f.1 := (Pine.fromSorted (Z:=Set.univ) (w.valid.valid s)).2
  obtain ⟨i,r,g'⟩ := y v₀ (lift _ a) (lift _ b) d (Set.subset_univ _) (Set.subset_univ _)
  rw [h _ a.bound] at r
  obtain ⟨i,r,rfl⟩ := r
  refine ⟨i,r,fun j u => ?_⟩
  exact (p.lt_iff_lt (q u) (s₀ r)).mp (g' _ ((w.slots.zone _ (b.bound.trans_le v₀) _).mp u))

theorem separate (u : Pine.Separate n f μ) (z : ∀ i, μ (e i) → φ i) :
    Pine.Separate m g φ := by
  intro k d l m h a b
  have p := d.trans_eq w.size
  have r := m.trans p
  have v (k) (h : k < f.1) : ∃ i, (f.2.1.2 k).1 = (e i).val ∧ (g.2.1.2 k).1 = i.val := by
    obtain ⟨j,s,t⟩ := w.valid.named k h
    obtain ⟨i,rfl⟩ := w.full k h s
    exact ⟨i,t,w.slots.pin k h i t⟩
  apply u k p l m _ (by rw [w.zone p,w.zone r,a])
  · obtain ⟨i,e₁,q⟩ := v k p
    obtain ⟨j,e₂,t⟩ := v l r
    rw [e₁,e₂,show i = j from Fin.ext (q.symm.trans (b.trans t))]
  intro i a y
  obtain ⟨j,rfl⟩ := w.full k p a
  exact h _ ((w.slots.zone k p _).mpr a) (z j y)

end Maps


end NR15.Cone
