import NR15.Chart.Fee

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

open NR53.Front NR53.Branched.Reduce NR53.Branched.Reduce.Peel
variable [DecidableEq F] {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {w : Fin p → ℤ} {L : Prices r h}
  {α : Spin.Structure (Fin n)} {m₀ : Bool} {t : Replace.Packet F}
  {D₀ : Marks F} {q₀ : Fin n → ℤ} {E : Change F p}
  {t₀ : Reduce.Peel.State F}


open NR53.Phase Restart
variable {τ : Reprice.Task (Ordinary.Name p S) m}

variable {d₀ : Packing.IndexStack F}

theorem Tracks.same {y y' : Surface F} (h : Tracks A J S y D₀)
    (t : y.1.1.1.1.1.1 = y'.1.1.1.1.1.1) (e : y.2 = y'.2) :
    Tracks A J S y' D₀ := by
  obtain ⟨U,o,g⟩ := h
  refine ⟨U,o,?_⟩
  unfold AlignedAt at *
  rwa [← t,← e]

theorem Tracks.patch {Y : Package F} (h : Tracks A J S (convert Y) D₀) (R : Mem (Grid F)) :
    Tracks A J S (convert (withBlocks Y R)) D₀ := by
  apply h.same
  · change Y.1.width = (withBlocks Y R).1.width
    rfl
  rfl

theorem Tracks.rejoining {y : Branched.Sheet F}
    (h : Tracks A J S (convert (refresh (sent y))) D₀) :
    Tracks A J S (resume y).1 D₀ := by
  change Tracks A J S (convert (refolded (copy (sent y)) (clips y))) D₀
  rw [refolded_eq]
  exact h.patch _

set_option maxHeartbeats 1800000 in
theorem Tracks.resumed (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h₀ : Tracks A J S (z,x,v) D₀) (c : Masks u K T) (e : Tight A w L J S K T) :
    Tracks A K T (resume (sheet r p z v l u x)).1 (renew (sheet r p z v l u x) D₀) := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,h.filed.length]
    exact a.peeled g tw
  have p₀ : Recorded A J (layout τ) (Restart.normalized z x).1 (renew (sheet r p z v l u x) D₀) := by
    change Recorded A J (layout τ) (Restart.normalized z x).1
      (update p z.1.1.1.1.1 v l.1 (initialArchive z) x.2 D₀)
    rw [Restart.normalized,h.filed.length]
    exact (h₀.recorded h.filed.length.symm g.names).peeled a g tw
  let y := transition (revision n r p v l u (Restart.normalized z x).1,(Restart.normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c e.sub
  apply Tracks.rejoining (y:=sheet r p z v l u x)
  rw [sent_eq,h.filed.length]
  exact (p₀.pivot b.1 c e).locate (X:=request r p z v u y) (b.1.next c e) loc

end NR15.Chart
