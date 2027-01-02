import NR15.Tier.SrDouble

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
   {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect
namespace Dual
variable {v v' : View F} {J : Matrix (Fin n) (Fin n) F}
variable {s : View F}

structure Saw (v : View F) (z : Cabinet F) (k : ℕ)
    (K J G : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (probe : ℕ → Fin n → F) : Prop where
  current : Seen v.1 z k K G x probe
  raw : Depicts (rows z) (transport G J) (G *ᵥ x) v.2.1
  copied : v.2.2 = cap (cols z) (rows z) z

theorem Saw.left (a : Saw s z k K J G x probe) : left s = leftTime z := a.current.left

theorem Saw.next (a : Saw s z k K J G x probe) (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G K) M)
    (y : D.c = G *ᵥ x) :
    Saw (renew s) (hopBack z) k K J (TickMatrix w * G) x probe := by
  have c := a.current.next w q y
  refine ⟨c,?_,refreshed s a.current.thin_eq c.thin_eq a.copied⟩
  have e : w.peel.family.c = (TickMatrix w * G) *ᵥ x := by
    rw [← Matrix.mulVec_mulVec,← y,TickMatrix,← Matrix.mulVec_mulVec,slide_vector,unfold_ray]
    rfl
  have t : Depicts (rows z) (transport G J) D.c s.2.1 := y.symm ▸ a.raw
  have i : Depicts (rows z) (transport G K) D.c s.1.1.2 := y.symm ▸ a.current.panel
  have r := advance_ok w t
  rw [jump_transport,transport_comp,e] at r
  change Depicts _ _ _ (advance s.1.1.1 (read s.1.1) s.2.1)
  have l : s.1.1 = (thin z,s.1.1.2) := Prod.ext a.current.thin_eq rfl
  rw [l,(step w q i a.current.bound).1]
  exact r

theorem walk (j : Walk R z P y)
    (r : Repair.Frame delay price α K x R z t G)
    (h : Separated delay price K) (m : Timed delay price α x)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G K) M)
    (u : Pulls G M W) (v : Preserves G color (shade n z))
    (b : Saw s z k K J G x probe) :
    ∃ G' N s' l, Passage delay price α K x (t+leftTime z) (evalAt n y.1.1.1.2) G' ∧
      Above (evalAt n y.1.1.1.2) (G' *ᵥ x) (α+(t+leftTime z)) ∧
      Pulls G' N W ∧ Preserves G' color (shade n y) ∧
      Reached A root y (transport G' K) (G' *ᵥ x) N ∧
      Saw s' y k K J G' x probe ∧ Trace s s' l := by
  induction j generalizing t G M s with
  | stop a e =>
    rw [e,Nat.cast_zero,add_zero]
    exact ⟨G,M,s,0,r.route,r.above a,u,v,⟨_,_,inferInstance,inferInstance,_,_,_,a,r.source,q⟩,
      b,.stop s (b.left.trans e)⟩
  | @step U H _ D R z y P w _ ih =>
    obtain ⟨L,q',u'⟩ := event w q
    rw [transport_comp] at q'
    have e : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    have p := b.next w q r.source
    have a : left (renew s) < left s := by
      rw [p.left,b.left,Look.spent]
      have := w.le
      have := w.pos
      omega
    obtain ⟨G',N,s',l,z₁,z₂,z₃,z₄,z₅,z₆,z₇⟩ :=
      ih (r.step h m w) q' (u'.comp u) (tick_side w v) p
    rw [← e]
    exact ⟨G',N,s',l+1,z₁,z₂,z₃,z₄,z₅,z₆,.go _ _ _ a z₇⟩

end Dual
end NR15.Small.Screen

