import NR15.Tier.WireRun
import NR15.Root.Deploy
import NR15.Digit.Bare

/-! Every stored frame yields one verified read. Dummy axes never
enter the live-pair sign check. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front NR53.Wedge
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR53.Branched NR53.Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F]
  {r p n h : ℕ} {S : Selection r} {z : Depot F} {L : Prices r h}
  {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n}

theorem live (q : Branched.Source A w J S τ C s z)
    (c : Branched.Chart A w J S L z R P f m g) (t : Twin (layout τ) s) :
    Active (Level.row (start z 0) n) (paint n (start z 0)) (Recording.label τ) (piles n (start z 0)) := by
  constructor
  · intro i
    rw [paint,Front.paint,Level.row]
    cases side (small n (start z 0).1.1.1.1.1.2) i <;> simp
  · intro i
    rcases τ.ends i with y|y
    · exact ⟨_,((τ.diff _).symm ∘ fun h => h.trans y.symm),by simp [Recording.label]⟩
    exact ⟨_,((τ.diff _) ∘ fun h => h.trans y.symm),by simp [Recording.label]⟩
  intro i k e b
  have l : τ.name k = τ.name i := by simpa [Recording.label] using congrArg τ.name e.symm
  cases a : τ.name i with
  | inl j =>
    have y : s (τ.fst (.inl j)) = s (τ.snd (.inl j)) := t j
    rw [paint,q.filed.trace.paint]
    rcases τ.pairs i a with v|v <;> rcases τ.pairs k (l.trans a) with r|r <;>
      rw [v,r] <;> first | rfl | exact y | exact y.symm
  | inr j =>
    have v : i ∈ protectedAxes f m := by
      refine ⟨g j,c.pins.marked j,?_⟩
      rcases q.filed.named c j with ⟨a',b'⟩
      exact (τ.pairs i a).symm.imp (fun r => r.trans b'.symm) (fun r => r.trans a'.symm)
    exact (b.ne' ((q.filed.trace.depth i).head.mp (c.flat i v))).elim

abbrev cabinet (z : Depot F) := clean (start z 0)

theorem source (q : Branched.Source A w J S τ C s z)
    (c : Branched.Chart A w J S L z R P f m g) :
    ∃ u, Source (cabinet z) (Recording.label τ) C u := by
  obtain ⟨u,b⟩ := q.filed.trace.closed c.stack
  obtain ⟨pin,me⟩ := Phys.printed (z:=start z 0) c.stack.root.data
  have e : width (start z 0) = n := q.filed.length
  change currentPin n (cabinet z) = _ at pin
  change entries n (cabinet z) = _ at me
  refine ⟨u,?_,q.base.alt,?_,?_⟩
  · rw [pin,me]
    change Settlement _ _ (Front.paint n (start z 0).1.1) _ _ _ _ _
    rw [q.filed.trace.paint]
    exact transfer e b
  · rw [me]
    refine ⟨D.form,fun i k y => ?_⟩
    exact (c.stack.root.priced i).lower k (by rwa [matrix_at])
  rw [pin]
  intro i k e'
  have x := c.stack.root.same i
  have y := c.stack.root.same k
  rw [show R.hub (R.ofAxis i) = R.hub (R.ofAxis k) from e'] at x
  have d := congrArg Fin.val (x.symm.trans y)
  simp only [tint] at d
  change evalAt n (start z 0).1.1.1.2 i % 2 = evalAt n (start z 0).1.1.1.2 k % 2
  unfold evalAt
  omega

def Shelved (x : Cabinet F) (root : Fin n → Fin n) (C : Matrix (Fin n) (Fin n) F) :=
  ∃ (E V : Type) (_ : Fintype E) (_ : Fintype V) (_ : DecidableEq V)
    (T : Board F (Fin n) E V) (D : Trail V) (g : E → Bands.Key n)
    (M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F),
    Print.Effective x T D g root M ∧ M 0 = Sector.inside (currentPin n x) C

theorem ready {x : Cabinet F} {root : Fin n → Fin n} {u : Fin n → Fin n → F}
    (m : Source x root C u) (b : Sound n x) (v : Cached n x) (h : Level.Clean n x)
    (d : Phys.Reader.Binary root) (l : Active (Level.row x n) (paint n x) root (piles n x)) :
    Shelved x root C ∧ ∃ K W, Computed x root C u K W := by
  obtain ⟨E,V,_,_,_,T,D,g,M,r,y,a,e,t⟩ := compile_trace b.order.parts d l (Sector.inner m.model)
  have c : Print.Effective x T D g root M := ⟨b,v,r,y,a,h,d,l⟩
  exact ⟨⟨E,V,inferInstance,inferInstance,inferInstance,T,D,g,M,c,e⟩,compute c m t⟩

theorem frame (q : Branched.Source A w J S τ C s z)
    (c : Branched.Chart A w J S L z R P f m g) (t : Twin (layout τ) s)
    (o : anchored z) (a : Rounds.Summed z) :
    let x := cabinet z
    let r := Recording.label τ
    Shelved x r C ∧ ∃ u K W, Source x r C u ∧ Computed x r C u K W := by
  have d : width (start z 0) = n := q.filed.length
  have b : Ordered n (start z 0) := by rw [anchored,q.filed.length] at o; exact o
  have r : Sound n (cabinet z) := sound c.stack.root.data (neat d b)
  have e : Cached n (cabinet z) :=
    cache d (fun i => a i.val (i.isLt.trans_eq q.filed.length.symm))
  obtain ⟨u,w⟩ := source q c
  obtain ⟨y,K,W,e⟩ := ready w r e (sanitised d) (Phys.Reader.binary τ) (matching d (live q c t))
  exact ⟨y,u,K,W,w,e⟩

end NR15.Tier.Wire.Reader
