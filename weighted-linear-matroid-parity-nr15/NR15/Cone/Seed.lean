import NR15.Cone.Firm
import NR15.Mast.Broad
import NR15.Cedar.Reset
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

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

structure Seed (n : ℕ) [NeZero n] (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h)
    (J : Selection p) (S : Selection r) (z : Depot F) (x : Tableau F)
    (v : Addr) (l : Ordinary.Answer) : Prop where
  right : Exact n (removed n x (initialArchive z)).1 (removed n x (initialArchive z)).2
  record : ∃ (τ : Reprice.Task (Ordinary.Name p S) n) (C : Matrix (Fin n) (Fin n) F)
      (s : Fin n → ℤ) (α : Spin.Structure (Fin n)),
    Branched.Filed τ C s z ∧ Archived (layout τ) α (nowPrice n z) (removed n x (initialArchive z)).1 false (removed n x (initialArchive z)).2 ∧
      Holds A w L J S (layout τ) z.1.1.1.1.2 v l (removed n x (initialArchive z)).1 ∧ Restart.Colors τ (removed n x (initialArchive z)).1 ∧
      ∀ i : Fin n, (removed n x (initialArchive z)).1.1.2.1 i.val = true ↔ i.val < z.1.1.1.1.2

set_option maxHeartbeats 1400000 in
theorem seed [NeZero n] (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) : Seed n A w L J S z x v l := by
  have a := Rounds.key_sound a₀.ready g₀
  obtain ⟨n',τ,C,s,h,g,_,m⟩ := a₀.shared
  have t : n' = n := h.filed.length.symm.trans dim
  subst n'
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have e : N = n := k.length.symm.trans dim
  subst N
  unfold Mast.Wide at o
  rw [dim] at a o
  obtain ⟨xs,q,b⟩ := Mast.collected h k a o
  have p : Quotes.Exact n (Branched.start z 0) x.2 := dim ▸ a₀.split
  obtain ⟨α,r,_⟩ := h.archive k m p
  have tw : Branched.Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have v₀ := r.peeled g tw
  obtain ⟨β,e₀⟩ := v₀.2.1
  obtain ⟨_,_,_,k₀,_⟩ := e₀.stored
  have d := legal k₀ e₀.length
  exact ⟨(first a₀ u₀ c₀ dim).trim q b v₀.2.2.2.1 d τ,τ,C,s,β,h.filed,e₀,
    v₀.1,Restart.colors (x:=x) k h.filed a₀.sparse m,fun i => Cedar.bits (x:=x) i h.filed m⟩


end NR15.Cone
