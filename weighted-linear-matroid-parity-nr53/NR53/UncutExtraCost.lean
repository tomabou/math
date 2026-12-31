import NR53.UncutLongMove

/-! Build the extended numerical rectangle with a scalar copy of each trial entry. The original rectangle is unchanged on the visible part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Extra
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}
open Timeline

section
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → Grid F}

def attach (n m r : ℕ) (f u : Grid F) :=
  rectangle (m+1+r) (n+1) (fun i j => if i < m+1 then f i j else u (i-(m+1)) (j-1))

def augment (n : ℕ) (z : Cabinet F) (f : Grid F) :=
  attach n z.1.1.1.1.1.2 z.1.2.1 f z.1.2.2

theorem retained (q : Depicts z.1.1.1.1.1.2 C c f) :
    Depicts z.1.1.1.1.1.2 C c (augment n z f) := by
  constructor
  · intro i
    rw [augment,attach,rectangle_in _ (by omega) (Nat.succ_lt_succ i.isLt),
      ite_eq_left (by omega)]
    exact q.source i
  intro i j h
  rw [augment,attach,rectangle_in _ (by omega) (Nat.succ_lt_succ j.isLt),ite_eq_left (by omega)]
  exact q.value i j h

theorem attached (z : Cabinet F) (n : ℕ) (f : Grid F) : Auxiliary n z (augment n z f) := by
  intro k l i
  rw [addr,augment,attach,rectangle_in _ (Nat.add_lt_add_left l _) (Nat.succ_lt_succ i.isLt),
    ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rfl

def test (z : Cabinet F) (n K N s : ℕ) (f : RankedGrid F) (L : ℕ) : Track.Launch F × (ℕ × Grid F) × ℕ :=
  (arguments z n K N s f,z.1.2,L)

def task (z : Cabinet F) (n K N s : ℕ) (f : RankedGrid F) (L : ℕ) :=
  (arguments z n K N s (augment n z f.1,f.2),z.1.2.1,L)

theorem combined {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Ordered n z) (b : Track.Entry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (s : Space z K₀) :
    ∃ k Q, let a := track z n K₀ N₀ s₀ k Q (augment n z f) ρ
           Timeline.Full J a ∧ Completed A root z a.reportAtEnd ∧
             Auxiliary n (conclude z) a.unload := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : Timeline.Full J (track z n K₀ N₀ s₀ k Q (augment n z f) ρ) :=
    ⟨expose h x y o q (retained g),b,a,r,e⟩
  exact ⟨k,Q,v,delivered h x y o b q (retained g) v,presented h (attached z n f) s v⟩

/-! The extended rectangle, the trial subrectangle and the bounded row minima are all paid at the scale of the numerical array. -/
section

structure Fits (n m r : ℕ) (t : ℝ) : Prop where
  area : (((m+1+r)*(n+1):ℕ):ℝ) ≤ t

variable {t₅ : ℝ}

namespace Fits
variable (j₅ : Fits n m k₄ t₅)
include j₅

theorem rows : ((m+1+k₄:ℕ):ℝ) ≤ t₅ :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans j₅.area
theorem cols : ((n+1:ℕ):ℝ) ≤ t₅ :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega))).trans j₅.area
theorem one : 1 ≤ t₅ := (show (1:ℝ) ≤ ((n+1:ℕ):ℝ) by simp).trans j₅.cols
theorem total : (k₄:ℝ)*((n:ℝ)+1) ≤ t₅ := by
  have q := (Nat.cast_le (α:=ℝ)).mpr
    (Nat.mul_le_mul_right (n+1) (Nat.le_add_left k₄ (m+1)))
  refine le_trans ?_ (q.trans j₅.area)
  simp

theorem sheet : (k₄:ℝ) ≤ t₅ ∧ (n:ℝ) ≤ t₅ ∧ (k₄:ℝ)*n ≤ t₅ :=
  ⟨(Nat.cast_le.mpr (Nat.le_add_left _ _)).trans j₅.rows,
   (Nat.cast_le.mpr (Nat.le_succ n)).trans j₅.cols,
   (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)).trans j₅.total⟩
end Fits

abbrev Reading (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Answer F

theorem paid_read {y : I → Answer F} (l : ∀ i, Fits (n₅ i) (m₅ i) (r₅ i) (T i)) :
    Paid F (fun i => (((n₅ i,m₅ i),r₅ i,L₅ i),y i))
      (fun i => readout (n₅ i) (m₅ i) (r₅ i) (L₅ i) (y i)) T := by
  let X := fun i => (((n₅ i,m₅ i),r₅ i,L₅ i),y i)
  have b : Budget T := fun i => (l i).one
  have q := Fixed.var (F:=F) (X:=Reading F)
  have u := Fixed.var (F:=F) (X:=((Reading F × ℕ) × ℕ))
  have r := q.fst.snd.fst
  have n := q.fst.fst.fst
  have m := u.fst.fst.fst.fst.snd
  have w := r.payRect n
    ((u.fst.fst.snd.snd.get ((m.inc (.num 1)).inc u.fst.snd)).get (u.snd.inc (.num 1)))
    X b (fun i => (l i).sheet)
  have a := q.snd.fst.fst.fst
  have v := a.fst.snd.pair (a.snd.fst.pair q.fst.snd.snd)
  have e := ((r.pair n).paid X b).pair (w.pair (v.paid X b))
  exact e.seq (Trials.report_cost _ b (fun i => (l i).total))

end

end

/-! The copying and readout costs are bounded by the same input volume even for zero trial rows. -/
section
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → RankedGrid F}

abbrev Input (F : Type) := Track.Launch F × (ℕ × Grid F) × ℕ

theorem fits (v : a₃.Sound) (x : Space a₃.start a₃.high) (d : 0 < δ) :
    Fits a₃.wide a₃.top a₃.start.1.2.1 (a₃.bound δ) :=
  ⟨(Nat.cast_le.mpr ((Nat.mul_le_mul x v.fit.cols).trans
    (v.board.trans (a₃.log_one.trans a₃.log_three)))).trans (v.budget_bound d)⟩

theorem paid_attach (l : ∀ i, Fits (n₅ i) (x₅ i).1.1.1.1.1.2 (x₅ i).1.2.1 (T i)) :
    Paid F (fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i))
      (fun i => task (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i)) T := by
  let X := fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i)
  have b : Budget T := fun i => (l i).one
  have q := Fixed.var (F:=F) (X:=Input F)
  have u := Fixed.var (F:=F) (X:=(Input F × ℕ) × ℕ)
  have m := q.fst.snd.fst.fst.fst.fst.fst.fst.snd.inc (Fixed.num 1)
  have r := m.inc q.snd.fst.fst
  have n := q.fst.fst.snd.fst.inc (Fixed.num 1)
  have y := u.fst.fst
  have j := u.fst.snd
  have a := y.seq m
  have w := Fixed.by_test (j.lt a) ((y.fst.snd.snd.fst.get j).get u.snd)
    ((y.snd.fst.snd.get (j.dec a)).get (u.snd.dec (.num 1)))
  have h := r.payRect n w X b (fun i =>
    ⟨(l i).rows,(l i).cols,by rw [← Nat.cast_mul];exact (l i).area⟩)
  have p := q.paid X b
  exact (p.fst.fst.pair (p.fst.snd.fst.pair (h.pair p.fst.snd.snd.snd))).pair (p.snd.fst.fst.pair p.snd.snd)

theorem paid_end (v : ∀ i, Timeline.Full J (A₃ i))
    (q : ∀ i, Auxiliary (A₃ i).wide (conclude (A₃ i).start) (A₃ i).unload)
    (x : ∀ i, Space (A₃ i).start (A₃ i).high) (d : 0 < δ) (L : I → ℕ) :
    Paid F (fun i => ((A₃ i).launch,(A₃ i).start.1.2.1,L i))
      (fun i => ((A₃ i).reportAtEnd,verdict (A₃ i).start (L i)))
      (fun i => (A₃ i).bound δ) := by
  have p := Paid.input (F:=F) (a:=fun i => ((A₃ i).launch,(A₃ i).start.1.2.1,L i))
    (T:=fun i => (A₃ i).bound δ)
  have y := p.fst.seq (Track.regular d v)
  have s := p.fst.snd.fst.fst.fst.fst.fst.fst.snd
  have m := ((p.fst.fst.snd.fst.pair s).pair p.snd).pair y
  have l (i : I) := fits (v i).toSound (x i) d
  exact y.pair ((m.seq (paid_read l)).congr (fun i => readout_eq (v i) (q i) (L i)))

/-! The deterministic stream program returns the moved state and all trial reports. Its input is the initial sparse state, the original numerical rectangle, the trial rows and a cut. -/
section

structure Run (J : Issuer F) where
  a : Track F
  f : Grid F
  L : ℕ
  valid : Timeline.Full J a
  size : Space a.start a.high
  input : augment a.wide a.start f = a.grid
  output : Auxiliary a.wide (conclude a.start) a.unload

namespace Run
variable (r : Run J)

def data := test r.a.start r.a.wide r.a.high r.a.cols r.a.window (r.f,r.a.ranking) r.L
def answer := (r.a.reportAtEnd,verdict r.a.start r.L)

theorem paid (J : Issuer F) (d : 0 < δ) :
    Paid F (fun r : Run J => r.data) (fun r => r.answer) (fun r => r.a.bound δ) := by
  have q (r : Run J) := fits r.valid.toSound r.size d
  have a := paid_attach (x₅:=fun r : Run J => r.a.start) (K₅:=fun r => r.a.high)
    (N₅:=fun r => r.a.cols) (s₅:=fun r => r.a.window) (L₅:=fun r => r.L) (f₅:=fun r => (r.f,r.a.ranking)) q
  have b := paid_end (A₃:=fun r : Run J => r.a) (J:=J) (fun r => r.valid)
    (fun r => r.output) (fun r => r.size) d (fun r => r.L)
  exact (a.congr (f:=fun r => (r.a.launch,r.a.start.1.2.1,r.L)) (fun r => by
    simp only [task,r.input];rfl)).seq b

end Run

abbrev Result (F : Type) := Answer F × Mem (Bool × ℤ)

def SpecificationAt (σ : Cabinet F → ℕ) (δ : ℝ) (p : Code F (Input F) (Result F)) (c : ℕ) : Prop :=
  ∀ {n K N s : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {z : Cabinet F} {f : Grid F} {ρ : Mem ℕ}
    {A C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
    {M : (Fin n → F) →ₗ[F] (Fin n → F)},
    Padding z.1.1.1.1.1.2 n K N s → Stacked R z P → Ordered n z → Track.Entry n z ρ →
    Uncut A root (piles n z) (Wedge.home R) D.B C M → Depicts z.1.1.1.1.1.2 C D.c f →
    Space z K → ∀ L : ℕ,
    ∃! r : Result F × ℕ, Returns p (test z n K N s (f,ρ) L) r.1 r.2 ∧
      Completed A root z r.1.1 ∧ r.1.2 = verdict z L ∧
      (r.2:ℝ) ≤ c * moveTime δ K N s (σ z)

theorem uniform_at (F : Type) [Field F] [DecidableEq F] (d : 0 < δ)
    (σ : Cabinet F → ℕ) (l : ∀ z, steps z ≤ σ z) :
    ∃ (p : Code F (Input F) (Result F)) (c : ℕ), 0 < c ∧ SpecificationAt σ δ p c := by
  obtain ⟨J⟩ := issuer F
  obtain ⟨p,c,h⟩ := Run.paid J d
  refine ⟨p,c+1,Nat.succ_pos _,?_⟩
  intro n K N s U H inst D R P z f ρ A C root M x y o b q g u L
  obtain ⟨k,Q,v,r,w⟩ := combined J x y o b q g u
  have a := h ⟨_,f,L,v,u,rfl,w⟩
  refine ⟨p.run (test z n K N s (f,ρ) L),⟨rfl,?_,?_,?_⟩,fun _ e => Eq.symm e.1⟩
  · exact (congrArg Prod.fst a.1).symm ▸ r
  · exact congrArg Prod.snd a.1
  · have eq : steps z = k := v.measured
    have p : k ≤ σ z := eq ▸ l z
    have m : moveTime δ K N s k ≤ moveTime δ K N s (σ z) := moveTime_mono δ K N s p
    exact a.2.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) m
      (by change 0 ≤ moveTime δ K N s k; unfold moveTime; positivity) (by positivity))

theorem uniform_events (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) :
    ∃ (p : Code F (Input F) (Result F)) (c : ℕ), 0 < c ∧ SpecificationAt steps δ p c := by
  exact uniform_at F d steps (fun _ => le_rfl)

end

/-! The integer clocks, dimensions and numerical data are the only inputs at run time. A preparation witness for each instance is used to certify the one and same code. -/
def Prepared (n : ℕ) (z : Cabinet F) (f : RankedGrid F) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)), ∃ A root C M,
    Stacked R z P ∧ Ordered n z ∧ Track.Entry n z f.2 ∧
      Uncut A root (piles n z) (Wedge.home R) D.B C M ∧ Depicts z.1.1.1.1.1.2 C D.c f.1

theorem paid_verdict_events (d : 0 < δ)
    (h : ∀ i, Prepared (n₅ i) (x₅ i) (f₅ i))
    (o : ∀ i, Padding (x₅ i).1.1.1.1.1.2 (n₅ i) (K₅ i) (N₅ i) (s₅ i))
    (g : ∀ i, Space (x₅ i) (K₅ i)) (L₅ : I → ℕ) :
    Paid F (fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i))
      (fun i => verdict (x₅ i) (L₅ i))
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i))) := by
  obtain ⟨p,c,_,r⟩ := uniform_events F d
  let X := fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i)
  have e (i) : (p.run (X i)).1.2 = verdict (x₅ i) (L₅ i) ∧
      ((p.run (X i)).2:ℝ) ≤ c * moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i)) := by
    obtain ⟨U,H,inst,D,R,P,A,root,C,M,a,b,q,u,v⟩ := h i
    obtain ⟨w,⟨eq,_,y,k⟩,_⟩ := r (o i) a b q u v (g i) (L₅ i)
    change p.run (X i) = w at eq
    rw [eq]
    exact ⟨y,k⟩
  have a : Paid F X (fun i => (p.run (X i)).1)
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i))) :=
    ⟨p,c,fun i => ⟨rfl,(e i).2⟩⟩
  exact a.snd.congr fun i => (e i).1

theorem paid_verdict (d : 0 < δ)
    (h : ∀ i, Prepared (n₅ i) (x₅ i) (f₅ i))
    (o : ∀ i, Padding (x₅ i).1.1.1.1.1.2 (n₅ i) (K₅ i) (N₅ i) (s₅ i))
    (g : ∀ i, Space (x₅ i) (K₅ i)) (L₅ : I → ℕ) :
    Paid F (fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i))
      (fun i => verdict (x₅ i) (L₅ i))
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (leftTime (x₅ i))) := by
  exact (paid_verdict_events d h o g L₅).mono (fun i => moveTime_mono _ _ _ _ (steps_le _))

end

end Extra
end Uncut

end NR53.Phys
