import NR53.OrientKeep
import NR53.ResetProgram

/-! Projection preserves membership on actual pair names after removal of two-axis frames and the interval-based contact update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

theorem Oriented.rejoining {y : Sheet F}
    (h : Oriented K (convert (refresh (sent y))).2.2 (convert (refresh (sent y))).2.1) :
    Oriented K (resume y).1.2.2 (resume y).1.2.1 := fun i => h i

theorem Oriented.normal (o : Oriented J v x) (z : Depot F) :
    Oriented J v (normalized z x).1 := fun i => o i

set_option maxHeartbeats 1800000 in
theorem Oriented.resumed (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (o : Oriented J v x) (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := resume (sheet r p z v l u x)
    Oriented K y.1.2.2 y.1.2.1 := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (normalized z x) := by
    rw [normalized,h.filed.length]
    exact a.peeled g tw
  have p₀ : Oriented J v (normalized z x).1 := o.normal z
  let y := transition (revision n r p v l u (normalized z x).1,(normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c e.sub
  apply Oriented.rejoining (y:=sheet r p z v l u x)
  rw [sent_eq,h.filed.length]
  exact loc.side (p₀.exchange b.1 c e)

end NR53.Branched.Restart
