import NR53.ExtractReady
import NR53.AdaptWork
import NR53.BookFromMasks
import NR53.ExtractMap
import NR53.ExtractFaithful

/-! The actual cutoff of a full, short or intermediate ordinary request determines its gain and selected singleton set. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}

section
open Book
variable {b : Argument F}
open Groups
variable {π σ : Fin N → ℤ}
  {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
variable [DecidableEq F] {z : Region} {B : H → Set (Fin (Labels.count b))}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
  {A : Form F (Fin N → F)} {cost : Fin (Labels.count b) → ℤ}
universe u
open NR53.Interval
variable {o : x.Index d} {k u₀ t L : ℕ} {c : Bool}

def stopAt (k : ℕ) (z : Request F) :=
  if z.2.2.2 then z.1.r else if z.2.1^8 < z.2.2.1 then cut k z else
    if z.2.2.1 < z.2.1^5 then z.1.r else cut k z

theorem from_resolve (k : ℕ) (r : Request F) (p : 0 < r.1.r) :
    r.1.From (stopAt k r) (resolve k r) := resolve_ok k r p

structure Plan (b : Argument F) (z : Region) (R : Hubs D H) (S : Set H)
    (a : ArrayFor d (Fin x.c) x.tray) (π σ : Fin N → ℤ)
    (A : Form F (Fin N → F)) (Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b)))
    (cost : Fin (Labels.count b) → ℤ) : Prop where
  offered : ∃ (o : x.Index d) (m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1),
    Loom.Describes x d o a m ∧ Table b a m
  layout : ∃ ι, Allocation R S a ι
  typed : Typed (sheet b) R S π σ
  first : root b = true
  price : ∃ B, Groups.Prices R S π σ A Q cost B
  lower : ∀ v : Answer, Linked.{u} (feed b v) z R S π σ Q

theorem Plan.call [Fintype U] (p : Plan.{u} b z R S a π σ A Q cost)
    (v : x.From L y) :
    Call.{u} F (feed b y) z (Groups.Result Q S (fixed a y) π σ A cost) := by
  obtain ⟨o,m,l,j⟩ := p.offered
  exact prepare j p.layout.choose_spec (l.offered D.form v) p.typed p.first
    p.price.choose_spec (p.lower y)

/-! Runtime and correctness for a single ordinary request followed by physical recovery. The recovered pair mask is read from the same execution that incurs the search and descent costs. -/
section
variable {δ : ℝ}

abbrev Input (F : Type) := Argument F × Request F
abbrev Output (F : Type) := Answer × Labels.Return F

def chain (s : Code F (Request F) Answer) (p : Code F (Book.Pair F) (Labels.Return F)) :
    Code F (Input F) (Output F) :=
  (Code.pair .fst (.seq .snd s)).seq (.pair .snd p)

theorem executed (s : Code F (Request F) Answer)
    (p : Code F (Book.Pair F) (Labels.Return F)) (b : Argument F) (x : Request F) :
    (chain s p).run (b,x) =
      let q := s.run x
      let n := p.run (b,q.1)
      ((q.1,n.1),q.2+n.2) := by
  simp [chain,Code.run]

def charge (k : ℕ) (δ : ℝ) (x : Request F) (n : ℕ) :=
  (NR53.Interval.net k x:ℝ) * NR53.Interval.rate δ x.2.1 n

structure Allowed (x : Request F) (n : ℕ) : Prop where
  pos : 0 < x.1.r
  rows : x.1.r ≤ x.2.1^12
  cap : spanSize x.1.baseInput ≤ n

theorem search (F : Type) [Field F] [DecidableEq F] (k : ℕ) (e : 0 < δ) :
    ∃ (s : Code F (Request F) Answer) (K : ℕ),
      ∀ (x : Request F) (n : ℕ), Allowed x n →
        (s.run x).1 = resolve k x ∧ ((s.run x).2:ℝ) ≤ K * charge k δ x n := by
  let Z := {u : Request F × ℕ // Allowed u.1 u.2}
  obtain ⟨s,C,t⟩ := paid_resolve k e (fun u : Z => u.val.1) (fun u => u.val.2)
    (fun u => u.property.pos) (fun u => u.property.rows) (fun u => u.property.cap)
  exact ⟨s,C,fun x n h => t ⟨(x,n),h⟩⟩

/-! One program performs the chosen W.7 tier and P.13 recovery. Its result gives both the ordinary gain and the exact price of an actual named support with the same consumed singleton set. -/
theorem program (F : Type) [Field F] [DecidableEq F] (k : ℕ) (e : 0 < δ) :
    ∃ (p : Code F (Input F) (Output F)) (K L : ℕ),
      ∀ (b : Argument F) (r : Request F) (n : ℕ) (z : Region),
      ∀ {U H : Type} [Fintype U] {N : ℕ} {D : Skew.Family F (Fin N) U}
        {R : Hubs D H} {S : Set H} {d : Fan (Fin N) (Fin r.1.a) (Fin r.1.h)}
        {a : ArrayFor d (Fin r.1.c) r.1.tray} {π σ : Fin N → ℤ}
        {A : Form F (Fin N → F)}
        {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
        {cost : Fin (Labels.count b) → ℤ},
      Allowed r n → Plan.{u} b z R S a π σ A Q cost →
      ∃! v : Output F × ℕ, Returns p (b,r) v.1 v.2 ∧
        v.1.1 = resolve k r ∧ r.1.From (stopAt k r) v.1.1 ∧
        (fixed a v.1.1).card = 2*r.1.profit v.1.1 ∧
        Groups.Result Q S (fixed a v.1.1) π σ A cost v.1.2 ∧
        (v.2:ℝ) ≤ K * charge k δ r n + L * target δ z.m z.N := by
  obtain ⟨s,K,t⟩ := search F k e
  obtain ⟨p,L,f⟩ := from_masks.{u} F e
  refine ⟨chain s p,K,L,?_⟩
  intro b r n z U H _ N D R S d a π σ A Q cost h v
  obtain ⟨x,y⟩ := t r n h
  have j := from_resolve k r h.pos
  obtain ⟨u,⟨m,g,w⟩,_⟩ := f _ _ _ _ (v.call j)
  unfold Returns at m
  refine ⟨(chain s p).run (b,r),⟨rfl,?_⟩,fun _ i => i.1.symm⟩
  rw [executed]
  simp only [x,m,Nat.cast_add]
  exact ⟨trivial,j,size j,g,add_le_add y w⟩

end

end

/-! Decode the original pair IDs by XOR and look up the actual remaining units through the supplied permutation. The two loops access one bit per read. -/
section
open Substitute.Pool
open scoped symmDiff
variable {r p : ℕ} {I : Selection r} {J : Selection p} {e : ↥I ≃ ↥(loose x.r x.k)}

abbrev KeyData := (ℕ × ℕ) × Answer × Mem ℕ

def result (d : KeyData) (v : Output F) : Answer :=
  (tab false d.1.2 (fun i => d.2.1.1 i ^^ v.2.2.2 i),
   tab false d.1.1 (fun i => d.2.1.2 i && v.1.2 (d.2.2 i)))

variable {v : Output F} {b : Answer} {f : Mem ℕ}

omit [Field F] in
theorem pair_result :
    chosen p (result ((r,p),b,f) v).1 = chosen p b.1 ∆ chosen p v.2.2.2 := by
  ext i
  rw [chosen_iff,mem_symmDiff]
  simp only [result,tab_in _ _ i.isLt,chosen_iff]
  cases b.1 i.val <;> cases v.2.2.2 i.val <;> simp

theorem unit_result (j : I = chosen r b.2) (m : ∀ i : ↥I, f i.val.val = (e i).val.val) :
    chosen r (result ((r,p),b,f) v).2 = carry e.symm (x.left v.1) := by
  ext i
  rw [chosen_iff]
  simp only [result,tab_in _ _ i.isLt,Bool.and_eq_true,← chosen_iff (p:=r),← j]
  by_cases h : i ∈ I
  · have u := carry_mem (e:=e.symm) (T:=x.left v.1) (e ⟨i,h⟩)
    rw [e.symm_apply_apply] at u
    rw [u,and_iff_right h,m ⟨i,h⟩]
    exact chosen_iff.symm
  · exact iff_of_false (fun z => h z.1) (fun z => h (carry_sub z))

theorem decode_cost [DecidableEq F] :
    ∃ (q : Code F (KeyData × Output F) Answer) (C : ℕ),
      ∀ b v, (q.run (b,v)).1 = result b v ∧
        ((q.run (b,v)).2:ℝ) ≤ C * ((b.1.1:ℝ)+b.1.2+1) := by
  let X := KeyData × Output F
  have t : Budget (fun z : X => (z.1.1.1:ℝ)+z.1.1.2+1) := fun z => by
    exact le_add_of_nonneg_left (by positivity)
  have h := Fixed.var (F:=F) (X:=X)
  have i := Fixed.var (F:=F) (X:=X × ℕ)
  have q := i.fst.fst.snd
  have p := h.fst.fst.snd.payTab (.bit false)
    ((q.fst.fst.get i.snd).xor (i.fst.snd.snd.snd.snd.get i.snd)) id t (fun z => by dsimp; linarith [(Nat.cast_nonneg (α:=ℝ) z.1.1.1)])
  have r₁ := h.fst.fst.fst.payTab (.bit false)
    ((q.fst.snd.get i.snd).both (i.fst.snd.fst.snd.get (q.snd.get i.snd))) id t (fun z => by dsimp; linarith [(Nat.cast_nonneg (α:=ℝ) z.1.1.2)])
  obtain ⟨q,C,c⟩ := p.pair r₁
  exact ⟨q,C,fun b v => c (b,v)⟩

end

/-! The outcome of each tier, measured back in the original weighted problem. Exhaustion is global. Otherwise the ordinary progress bound still applies. -/
section
open Book
variable {b : Argument F}
open Groups
variable {π σ : Fin N → ℤ}
  {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
variable [DecidableEq F] {z : Region} {B : H → Set (Fin (Labels.count b))}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
  {A : Form F (Fin N → F)} {cost : Fin (Labels.count b) → ℤ}
universe u
open NR53.Interval
variable {o : x.Index d} {k u₀ t L : ℕ} {c : Bool}
variable {δ : ℝ}

section
open scoped symmDiff
variable {r e₀ : ℕ} {L₀ : NR53.Prices r e₀} {A₀ : Mat F r (Labels.count b)}
 {w : Fin (Labels.count b) → ℤ} {J : Selection (Labels.count b)} {I : Selection r}
 {u₁ : ↥I → Fin N} {e : ↥I ≃ ↥(loose x.r x.k)} 

omit [DecidableEq F] in
theorem Allowed.cutoff {t : Request F} {n : ℕ} (h : Allowed t n) (v : 0 < k) :
    0 < stopAt k t := by
  have a : 0 < t.2.1 := Nat.pos_of_ne_zero fun e => by
    have := h.pos.trans_le h.rows
    simp [e] at this
  have w : 0 < cut k t := Nat.mul_pos v (pow_pos a _)
  unfold stopAt
  split_ifs <;> first | exact w | exact h.pos

theorem Plan.outcome [Fintype U] (h : Plan.{u} b z R S a π σ A Q cost)
    (f : Faithful A₀ w L₀ J I R S u₁ π σ A Q cost)
    (g : ∀ i, singlesAt a (e i) = u₁ i)
    {v : Labels.Return F} (l : 0 < L) (j : x.From L y)
    (q : Groups.Result Q S (fixed a y) π σ A cost v) :
    let K := J ∆ Substitute.Pool.chosen (Labels.count b) v.2.2
    let T := carry e.symm (x.left y)
    Tight A₀ w L₀ J I K T ∧ T.card + 2 * x.profit y = I.card ∧
      (MaxTie A₀ w L₀ J I K T ∨ L ≠ x.r ∧ L ≤ x.length y ∧ 0 < x.profit y) := by
  obtain ⟨o,m,p,_⟩ := h.offered
  obtain ⟨s,t⟩ := p.interval D.form j l
  have b₀ := f.out g q
  have d := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe,Loom.loose_count] at d
  refine ⟨b₀,?_,?_⟩
  · rw [carry_count s.sub,d]
    exact j.volume
  · by_cases e₀ : L = x.r
    · exact .inl (f.best h.layout.choose_spec g b₀ (p.last D.form (e₀ ▸ j)))
    exact t.imp (f.best h.layout.choose_spec g b₀) (fun t => ⟨e₀,t⟩)

end

/-! One deterministic run evaluates the ordinary cutoff, recovers the weighted changes and writes both original masks. A nonmaximum result certifies actual progress at the stated cutoff. -/
section

abbrev Job (F : Type) := KeyData × Input F
abbrev Readout (F : Type) := Output F × Answer

def read (p : Code F (Input F) (Output F)) (q : Code F (KeyData × Output F) Answer) :
    Code F (Job F) (Readout F) :=
  (Code.pair .fst (.seq .snd p)).seq (.pair .snd q)

theorem read_run (p : Code F (Input F) (Output F)) (q : Code F (KeyData × Output F) Answer)
    (a : KeyData) (b : Input F) :
    (read p q).run (a,b) =
      let z := p.run b
      let t := q.run (a,z.1)
      ((z.1,t.1),z.2+t.2) := by simp [read,Code.run]

open Substitute.Pool

theorem weighted (F : Type) [Field F] [DecidableEq F] {k : ℕ} (v : 0 < k) (e : 0 < δ) :
    ∃ (p : Code F (Job F) (Readout F)) (K L M : ℕ),
      ∀ (b : Argument F) (r : Request F) (n : ℕ) (z : Region),
      ∀ {U H : Type} [Fintype U] {N : ℕ} {D : Skew.Family F (Fin N) U}
        {R : Hubs D H} {S : Set H} {d : Fan (Fin N) (Fin r.1.a) (Fin r.1.h)}
        {a : ArrayFor d (Fin r.1.c) r.1.tray} {π σ : Fin N → ℤ}
        {A : Form F (Fin N → F)}
        {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin (Labels.count b))}
        {cost : Fin (Labels.count b) → ℤ}
        {m h : ℕ} {P : NR53.Prices m h} {E : Mat F m (Labels.count b)}
        {w : Fin (Labels.count b) → ℤ} {s : Answer}
        {u₁ : ↥(chosen m s.2) → Fin N} {f : Mem ℕ}
        {q : ↥(chosen m s.2) ≃ ↥(loose r.1.r r.1.k)},
      Allowed r n → Plan.{u} b z R S a π σ A Q cost →
      Faithful E w P (chosen (Labels.count b) s.1) (chosen m s.2) R S u₁ π σ A Q cost →
      (∀ i, singlesAt a (q i) = u₁ i) → (∀ i, f i.val.val = (q i).val.val) →
      ∃! t : Readout F × ℕ,
        Returns p (((m,Labels.count b),s,f),b,r) t.1 t.2 ∧
        let y := t.1.1.1
        let K₀ := chosen (Labels.count b) t.1.2.1
        let T := chosen m t.1.2.2
        let J := chosen (Labels.count b) s.1
        let I := chosen m s.2
        y = resolve k r ∧ r.1.From (stopAt k r) y ∧
        Tight E w P J I K₀ T ∧ T.card + 2 * r.1.profit y = I.card ∧
        (MaxTie E w P J I K₀ T ∨ stopAt k r ≠ r.1.r ∧
          stopAt k r ≤ r.1.length y ∧ 0 < r.1.profit y) ∧
        (t.2:ℝ) ≤ K * charge k δ r n + L * target δ z.m z.N +
          M * ((m:ℝ) + Labels.count b + 1) := by
  obtain ⟨p,K,L,l⟩ := program.{u} F k e
  obtain ⟨d,M,H₀⟩ := decode_cost (F:=F)
  refine ⟨read p d,K,L,M,?_⟩
  intro b r n z U H _ N D R S fan a π σ A Q cost m h P E w s u₁ f q hrs hp hf hg hq
  obtain ⟨x,⟨w₀,y,j,_,u₀,time⟩,_⟩ := l b r n z hrs hp
  obtain ⟨o,m₀⟩ := H₀ ((m,Labels.count b),s,f) x.1
  have out := hp.outcome hf hg (hrs.cutoff v) j u₀
  unfold Returns at w₀
  refine ⟨(read p d).run (((m,Labels.count b),s,f),b,r),⟨rfl,?_⟩,fun _ j => j.1.symm⟩
  rw [read_run]
  simp only [w₀,o,pair_result,unit_result rfl hq,Nat.cast_add]
  exact ⟨y,j,out.1,out.2.1,out.2.2,add_le_add time m₀⟩

end

end

end Extract

end NR53.Recovery
