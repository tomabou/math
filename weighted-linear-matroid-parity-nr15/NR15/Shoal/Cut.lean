import NR15.Shoal.Link

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

theorem partition {z' : Cabinet F}
    (e : Challenge τ A c L J l v d old newer labels b o z x K M)
    (r : Desk τ z' x u B) (a : Exposed n d z' u)
    (m : Books z (currentPin n z') (piles n z'))
    (v₀ : Bounded P u (hits (Branched.layout τ) old newer) W H)
    (d₀ : P.2.1 = d) :
    Lower τ A c L J l z' x (batch n d p H v old newer z' x) u.matrix B := by
  obtain ⟨t,j⟩ := m.ready a.width a.proper r.roots r.separate
  have h : Organized (readColors n x) (slips z') := by
    rw [e.side];exact j
  obtain ⟨f,α,q,B₀,D,t₀,g⟩ :=
    Middle.slice a.width a.rows a.proper e.bound r.roots r.separate t h r.leaf r.side
      r.physical e.holds e.twin H old newer
  exact ⟨f,⟨α,q,B₀,D,t₀,g⟩,seen (s:=batch n d p H v old newer z' x) a v₀ d₀ rfl g.colors⟩

structure Cut (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (l : Ordinary.Answer) (z : Cabinet F) (x : Tableau F) (s : Raise.Batch F)
    (P : Mouth.Scale) (W : ℕ) (u : Bank.Old F n)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  desk : Desk τ z x u M
  showAt : Exposed n s.rows z u
  bound : Bounded P u (hits (Branched.layout τ) s.input.old s.input.next) W s.cap
  head : s.heads = (Repair.printed z).2.1
  low : Lower τ A c L J l z x s u.matrix M

theorem cut (e : Challenge τ A c L J l v d old newer labels b o z x K M)
    (r : Valid (source τ z x old newer P k) m y u)
    (g : Sizes P W H) (d₀ : P.2.1 = d)
    (h : finished (source τ z x old newer P k) u) :
    ∃ B, Cut τ A c L J l (floor d y) x (batch n d p H v old newer (floor d y) x) P W u B := by
  have a := expose r d
  obtain ⟨B,s,t⟩ := desk e r.state a
  have v₀ : Bounded P u (hits (Branched.layout τ) old newer) W H :=
    g.bounds (τ:=τ) r.state rfl h
  exact ⟨B,s,a,v₀,rfl,partition e s a t v₀ d₀⟩


end NR15.Shoal
