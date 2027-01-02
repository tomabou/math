import NR15.Chart.Transport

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

theorem Recorded.clean {f : Refill.File F} {c : Mem F}
    (h : Recorded A J (layout τ) f.table D₀) (z₀ : Restart.Marks τ c)
    (b : Flip.Encodes f.table.1 D (rowBits m f.rows)) :
    Recorded A J (layout τ) (cleanFile f c).table D₀ := by
  have t : Spin.physical (matrixForm b.alt) = D := by ext i j; exact matrix_at b.alt i j
  obtain ⟨U,s,k⟩ := h
  rw [same_board b] at k
  have g := table_read (x:=f) (H:=matrixForm b.alt) z₀ (by rw [t];exact b)
  refine ⟨U,s,?_⟩
  rw [same_board g]
  apply k.omitAux
  intro i j o e
  change (mute τ (matrixForm b.alt)).val _ _ = _
  rw [mute_at,ite_eq_right (not_or.mpr ⟨o,e⟩)]
  exact matrix_at b.alt i j

theorem Recorded.arrange {f : Branched.Shrink F} {e : Fin m ↪ Fin n} {v' : Addr} {c : Mem F}
    (h : Recorded A J a f.2.1 D₀) (b : Holds A w L J S a d v l f.2.1)
    (o : Maps τ a e) (g : Assign f.1 e (leafBits n f.2.1))
    (mk : Restart.Marks τ c) (names : Branched.Names (layout τ) v') :
    Tracks A J S (convert (Restart.clean (Restart.arrange f v' c))) D₀ := by
  obtain ⟨M,s,_,q,_⟩ := b.form
  have eq : leafBits n f.2.1 = s := funext q.color
  subst s
  have y := g.board (x:=f) q
  rw [g.rows_first] at y
  have r : Retains a (layout τ) e := ⟨e.injective,Subset.rfl,o.pair,o.unit⟩
  have h' : Recorded A J (layout τ) f.table D₀ := by
    obtain ⟨U,t,k⟩ := h
    rw [same_board q] at k
    refine ⟨U,t,?_⟩
    rw [same_board y]
    exact k.sub r
  have m₀ := h'.clean (f:=(Restart.arrange f v' c).1) mk y
  exact m₀.tracks (z:=(convert (Restart.clean (Restart.arrange f v' c))).1) g.size.symm names

theorem Recorded.locate {X : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
    (h : Recorded A J a X.2.1 D₀) (b : Holds A w L J S a d v l X.2.1)
    (o : Locates X.1 a f₀) : Tracks A J S (convert (refresh X)) D₀ := by
  obtain ⟨e,g,r⟩ := o.inside X.2.1.1.2.1
  obtain ⟨τ,u,_⟩ := renamed w J r
  exact h.arrange (f:=(copy X).1) b (o.maps u) g (o.mark g u) (o.names g u)

end NR15.Chart
