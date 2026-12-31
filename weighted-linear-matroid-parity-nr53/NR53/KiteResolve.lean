import NR53.KiteMachine

/-! Retain the full tagged witness alongside the minimum residual count or a justified restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Extract
section
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N} {o : x.Index d} {T : Finset U} {L : ℕ}
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}
open NR53.Interval Substitute.Pool
variable {M : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
  {k n : ℕ} {p : Machine F k δ} {r : ℕ} {I : Selection r}
  {u₁ : ↥I → Fin N} {e : ↥I ≃ ↥(loose x.r x.k)}

theorem root_outcome [Fintype U] (z : Loom.Describes x d o a M)
    (h : Allocation R S a ι) (g : ∀ i, singlesAt a (e i) = u₁ i)
    {v : Labels.Return F} (l : 0 < L) (j : x.From L y)
    (q : Groups.Result Q S (fixed a y) π σ A cost v) :
    let T := carry e.symm (x.left y)
    T ⊆ I ∧ Groups.Result Q S (removed u₁ T) π σ A cost v ∧
      T.card + 2 * x.profit y = I.card ∧
      (Minimal R S u₁ T ∨ L ≠ x.r ∧ L ≤ x.length y ∧ 0 < x.profit y) := by
  obtain ⟨s,t⟩ := z.interval D.form j l
  have d := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe,Loom.loose_count] at d
  refine ⟨carry_sub,?_,?_,?_⟩
  · rw [omitted g]; exact q
  · rw [carry_count s.sub,d]
    exact j.volume
  · by_cases e₀ : L = x.r
    · exact .inl (minimal h g (z.last D.form (e₀ ▸ j)))
    exact t.imp (minimal h g) (fun t => ⟨e₀,t⟩)

end

/-! The ordinary answer used for the upper probes and the mask used for decoding are precisely those charged by the machine. -/
section
open Finset Book NR53.Recovery.Labels Ordinary Packing NR53.Interval Branched.Rescan.Period
variable {F : Type} [Field F] [DecidableEq F] {k n m W j : ℕ} {δ β : ℝ}

section
variable (p : Machine F k δ)

def Machine.core := chain p.find p.top
def Machine.reader := Extract.read p.core p.decode
def Machine.code := p.prepare.seq p.reader

theorem Machine.core_run (b : Argument F) (r : Request F) (v : Allowed r n) :
    p.core.run (b,r) =
      let y := resolve k r
      let t := p.top.run (b,y)
      ((y,t.1),(p.find.run r).2+t.2) := by
  rw [core,executed]
  simp only [(p.exact r n v).1]

theorem Machine.read_run (l : KeyData) (b : Argument F) (r : Request F) :
    p.reader.run (l,b,r) =
      let t := p.core.run (b,r)
      ((t.1,result l t.1),t.2+(p.decode.run (l,t.1)).2) := by
  rw [reader,Extract.read_run]
  simp only [(p.back l _).1]

theorem Machine.code_run (a : Command F) :
    p.code.run a =
      let t := p.reader.run (makeJob a)
      (t.1,(p.prepare.run a).2+t.2) := by
  rw [code,Code.run,(p.front a).1]

end

/-! Use two observed cardinalities in the estimate. The first comes from the reduced root and the second from the returned label mask. -/
section
open Substitute.Pool
variable {p : Machine F k δ} {b : Argument F} {z : Request F} {t : Output F}

def usedLabels (l : ℕ) (o : Output F) := (chosen l o.2.2.2).card

def Machine.amount (p : Machine F k δ) (β : ℝ) (m W j n : ℕ) (z : Request F)
    (l a : ℕ) (o : Output F) :=
  p.findC * charge k δ z n +
    p.topC * crownTime δ β m W j a (usedLabels l o)

def Machine.invoice (p : Machine F k δ) (β : ℝ) (m W j n : ℕ) (z : Request F)
    (r l : ℕ) (o : Output F) (c : ℕ) :=
  ∃ a, a ≤ 3*z.1.length o.1 ∧ (c:ℝ) ≤ p.amount β m W j n z l a o +
    p.decodeC * ((r:ℝ)+l+1)

theorem Machine.run_paid {C : Labels.Return F → Prop} (v : Allowed z n)
    (h : Supported δ p.small β m W j (Book.feed b (resolve k z)) C)
    (l : (shortPage (Book.feed b (resolve k z))).n true ≤ 3*z.1.length (resolve k z)) :
    let t := p.core.run (b,z)
    t.1.1 = resolve k z ∧ C t.1.2 ∧
      ∃ a, a ≤ 3*z.1.length t.1.1 ∧ (t.2:ℝ) ≤ p.amount β m W j n z (count b) a t.1 := by
  obtain ⟨g,c⟩ := p.root (a:=(b,resolve k z)) h
  rw [p.core_run _ _ v]
  refine ⟨rfl,g,_,l,?_⟩
  simp only [Nat.cast_add]
  exact add_le_add (p.exact z n v).2 c

/-! Charge both decoding scans after the unique run used for the root witness. -/
theorem Machine.decoded {C : Labels.Return F → Prop} (v : Allowed z n)
    (h : Supported δ p.small β m W j (Book.feed b (resolve k z)) C)
    (l : (shortPage (Book.feed b (resolve k z))).n true ≤ 3*z.1.length (resolve k z))
    (r : ℕ) (s : Answer) (f : Mem ℕ) :
    let d : KeyData := ((r,count b),s,f)
    let t := p.reader.run (d,b,z)
    t.1.1.1 = resolve k z ∧ C t.1.1.2 ∧ t.1.2 = result d t.1.1 ∧
      p.invoice β m W j n z r (count b) t.1.1 t.2 := by
  obtain ⟨e,u,a,r₀,w⟩ := p.run_paid v h l
  dsimp only
  rw [p.read_run]
  refine ⟨e,u,rfl,a,r₀,?_⟩
  simp only [Nat.cast_add]
  exact add_le_add w (p.back _ _).2

end

end

/-! Keep real and deferred tags in the same vector. Every initial segment of real labels can be read without interpreting a virtual label as an original pair. -/
section
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack

section
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N} {o : x.Index d} {T : Finset U} {L : ℕ}
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}
open NR53.Interval Substitute.Pool
variable {M : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
  {k n : ℕ} {p : Machine F k δ} {r : ℕ} {I : Selection r}
  {u₁ : ↥I → Fin N} {e : ↥I ≃ ↥(loose x.r x.k)}
open scoped symmDiff
variable {s : Answer} {f : Mem ℕ} {l : ℕ} {z : Request F} {t : Readout F}

def Residual (k : ℕ) (z : Request F) (l r : ℕ) (s : Answer)
    {D : Skew.Family F (Fin N) U} (R : Hubs D H) (S : Set H)
    (u : ↥(chosen r s.2) → Fin N) (π σ : Fin N → ℤ)
    (A : Form F (Fin N → F)) (Q : H → Tagged F (Fin N) (Fin l))
    (cost : Fin l → ℤ) (t : Readout F) :=
  let I := chosen r s.2
  let T := chosen r t.2.2
  let y := t.1.1
  y = resolve k z ∧ z.1.From (stopAt k z) y ∧
    (∀ p ≤ l, chosen p t.2.1 = chosen p s.1 ∆ chosen p t.1.2.2.2) ∧
    T ⊆ I ∧ Groups.Result Q S (removed u T) π σ A cost t.1.2 ∧
    T.card + 2*z.1.profit y = I.card ∧
    (Minimal R S u T ∨ stopAt k z ≠ z.1.r ∧ stopAt k z ≤ z.1.length y ∧ 0 < z.1.profit y)

omit [DecidableEq F] in
theorem prefix_result {t : Output F} (i : ℕ) (v : i ≤ l) :
    chosen i (result ((r,l),s,f) t).1 = chosen i s.1 ∆ chosen i t.2.2.2 := by
  ext b
  rw [chosen_iff,mem_symmDiff]
  simp only [result,tab_in _ _ (b.isLt.trans_le v),chosen_iff]
  cases s.1 b.val <;> cases t.2.2.2 b.val <;> simp

end

/-! Apply the same selected singleton assignment to the ordinary and physical answers. -/
section
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {z : NR53.Interval.Request F} {d : Fan (Fin N) (Fin z.1.a) (Fin z.1.h)}
  {a : ArrayFor d (Fin z.1.c) z.1.tray} {y : Answer}
  {ι : Fin z.1.c ⊕ Fin z.1.h → Fin N} {o : z.1.Index d} {T : Finset U} {L : ℕ}
open Book Groups Skew.Hubs Wedge.Recover NR53.Recovery.Labels
open NR53.Branched.Rescan.Period
variable [DecidableEq F] {δ β : ℝ} {p₀ : Solver F} {b : Argument F}
  {π σ : Fin N → ℤ} {m W j : ℕ} {w : H → ℕ}
  {Q : H → Tagged F (Fin N) (Fin (count b))} {A : Form F (Fin N → F)}
  {cost : Fin (count b) → ℤ} {B : H → Set (Fin (count b))}
  {Z : Finset (Fin N)}
open NR53.Interval Substitute.Pool
variable {M : Format (Fin N) (Key (Fin z.1.a) (Fin z.1.h)) F D.B z.1.2.1}
  {k n : ℕ} {p : Machine F k δ} {r : ℕ} {s : Answer}
  {u₁ : ↥(chosen r s.2) → Fin N} {e : ↥(chosen r s.2) ≃ ↥(loose z.1.r z.1.k)}
open scoped symmDiff
variable {f : Mem ℕ} {l : ℕ} {t : Readout F}

theorem Venue.resolve_job [Fintype U] (g : 0 < k)
    (v : Venue δ p.small β m W j b R S π σ Q w)
    (hs : Allowed z n) (l : Loom.Describes z.1 d o a M) (tb : Table b a M)
    (h : Allocation R S a ι) (pr : Groups.Prices R S π σ A Q cost B)
    (g₁ : ∀ i, singlesAt a (e i) = u₁ i) (g₂ : ∀ i, f i.val.val = (e i).val.val) :
    let t := p.reader.run (((r,count b),s,f),b,z)
    Residual k z (count b) r s R S u₁ π σ A Q cost t.1 ∧
    p.invoice β m W j n z r (count b) t.1.1 t.2 := by
  have q := from_resolve k z hs.pos
  obtain ⟨u,y⟩ := v.available l tb h pr q
  obtain ⟨v₀,v₁,v₂,v₃⟩ := p.decoded hs u y r s f
  have out := root_outcome l h g₁ (hs.cutoff g) q v₁
  refine ⟨?_,v₃⟩
  unfold Residual
  dsimp only
  rw [v₂,unit_result rfl g₂,v₀]
  exact ⟨rfl,q,prefix_result,out⟩

end

end

end NR53.Recovery.Extract
