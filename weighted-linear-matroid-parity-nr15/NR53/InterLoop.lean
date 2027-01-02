import NR53.InterTime
import NR53.InterData
import NR53.OfferCost
import NR53.Ledger
import NR53.RouteVisit

/-! Read the width from a certified batch and use the width-dependent chart implementation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}

section
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}
namespace Charged
variable (z : Charged s W f)

include z

theorem paid_bent (M : 2 < s) (_h : Budget Z)
    (x : I → Input F) (u : I → Answer) (y : I → Fragment)
    (b : I → Answer) (L : I → ℕ)
    (o : ∀ i, Offers (f.capacity (x i).rows) (x i) (u i) (y i)) (g : ∀ i, halt (x i) (b i) (L i) (y i) ≠ true)
    (p : ∀ i, 0 < (x i).rows)
    (le : ∀ i, bend (x i).rows (width (y i))*W (x i) ≤ Z i) :
    Paid F (fun i => (x i,u i,Swap.data (x i) (u i),y i))
      (fun i => Swap.data (x i) (y i).2.2) Z := by
  let a := fun i => (x i,u i,Swap.data (x i) (u i),y i)
  have t := fun i => passage (o i) (g i)
  have i := Paid.input (F:=F) (a:=a) (T:=Z)
  have k := i.snd.snd.snd
  have e := i.fst.pair (i.snd.fst.pair (i.snd.snd.fst.pair k.snd.snd))
  have local_le (i : I) (t : ℝ) (a : t ≤ 2*bend (x i).rows (width (y i))) :
      t*Greedy.rate s (x i) ≤ ((2:ℕ):ℝ)*Z i := by
    have u := z.cover _ (p i)
    have f : (0:ℝ) ≤ Greedy.rate s (x i) := by unfold Greedy.rate wideTime;positivity
    rw [Nat.cast_ofNat]
    exact (mul_le_mul a u f (mul_nonneg (by norm_num) (bend_pos _ _))).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (le i) (by norm_num))
  have a₀ := Swap.paid_inter_data z.square M x u (fun i => (y i).2.2)
    (fun i => width (y i)) (fun i => (t i).1) (fun i => (t i).2)
  exact e.seq (a₀.grow 2 (fun i => local_le i _ (inter_bend _ _)))

end Charged
end

/-! Record the actual reflected width. An unreflected final block needs only the offer. -/
section
variable {j : ℕ} {z : Cursor}

def bentUse (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) : ℝ :=
  (size P y.1:ℝ) +
    if halt x b L y then 0 else bend x.rows (width y)

def bentSpend (f : Service F) (x : Input F) (b : Answer) (L : ℕ) (z : Cursor) : ℝ :=
  if z.1 then 0 else bentUse (f.capacity x.rows) x b L (f.run (x,z.2.1))

def bentLedger (H : ℝ) (P r : ℕ) (z : Cursor) (q t : ℕ) : ℝ :=
  q + (q:ℝ)*(1+H) + t / (Real.sqrt r * H) + if z.1 then (P:ℝ) else 0

omit [Field F] in
theorem bent_ge (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) :
    (size P y.1:ℝ) ≤ bentUse P x b L y := by
  unfold bentUse
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  exact bend_pos _ _

omit [Field F] in
theorem bent_pos (P : ℕ) (x : Input F) (b : Answer) (L : ℕ) (y : Fragment) :
    1 ≤ bentUse P x b L y :=
  (show (1:ℝ) ≤ size P y.1 from by exact_mod_cast size_pos _ _).trans
    (bent_ge _ _ _ _ _)

variable {H : ℝ} (h₀ : 0 < H)
include h₀

theorem Stage.advance_bent (a : Stage (f.capacity x.rows) x b L j z q t) (p : 0 < x.rows) :
    ∃ i k, Stage (f.capacity x.rows) x b L (j+1) (step f x b L z) i k ∧
      bentLedger H (f.capacity x.rows) x.rows z q t + bentSpend f x b L z ≤ bentLedger H (f.capacity x.rows) x.rows (step f x b L z) i k := by
  by_cases g : z.1 = true
  · rw [step,ite_eq_left g,bentSpend,ite_eq_left g,add_zero]
    exact ⟨q,t,a.done g,le_rfl⟩
  let y := f.run (x,z.2.1)
  have c := f.gives x z.2.1 p a.valid
  rw [step,ite_eq_right g,offer,bentSpend,ite_eq_right g,bentUse]
  by_cases e : halt x b L y = true
  · rw [ite_eq_left e,ite_eq_left e]
    refine ⟨_,_,a.stop c e,?_⟩
    have s : (size (f.capacity x.rows) y.1:ℝ) ≤ f.capacity x.rows :=
      Nat.cast_le.mpr (size_le (f.pos p) _)
    simp only [bentLedger,g,ite_true,ite_false,Bool.false_eq_true,add_zero]
    exact add_le_add le_rfl s
  · rw [ite_eq_right e,ite_eq_right e]
    refine ⟨_,_,a.more g c e,?_⟩
    simp only [bentLedger,g,ite_false,Bool.false_eq_true,add_zero,Nat.cast_add,add_div,add_mul]
    have v : (1:ℝ) ≤ size (f.capacity x.rows) (f.run (x,z.2.1)).1 :=
      by exact_mod_cast size_pos _ _
    have g₀ := mul_le_mul_of_nonneg_right v
      (by positivity : (0:ℝ) ≤ (1+H))
    have u : bend x.rows (width (f.run (x,z.2.1))) ≤
        (1+H) + width (f.run (x,z.2.1))/(Real.sqrt x.rows * H) :=
      (min_le_right _ _).trans (inter_amortize h₀ _ _)
    linarith only [g₀,u]

theorem bent_travel (h : Valid (x,b)) (p : 0 < x.rows) (f : Service F) (L j : ℕ) :
    ∃ i k, Stage (f.capacity x.rows) x b L j (path f x b L j) i k ∧
      ∑ n ∈ range j, bentSpend f x b L (path f x b L n) ≤ bentLedger H (f.capacity x.rows) x.rows (path f x b L j) i k := by
  induction j with
  | zero => exact ⟨0,0,begin_stage h L,by simp [bentLedger,path,scan]⟩
  | succ j ih =>
    obtain ⟨i,k,a,t⟩ := ih
    obtain ⟨u,v,e,l⟩ := a.advance_bent h₀ p
    rw [sum_range_succ]
    exact ⟨u,v,e,(add_le_add t le_rfl).trans l⟩

end

/-! The actual execution satisfies both an affine estimate and the original thin-block bound. -/
section
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}

section

def bentStep (W : Input F → ℝ) (f : Service F) (x : Input F) (b : Answer) (L j : ℕ) :=
  1 + bentSpend f x b L (path f x b L j) * W x

def bentBill (W : Input F → ℝ) (f : Service F) (x : Input F) (b : Answer) (L : ℕ) :=
  W x + ∑ j ∈ range x.rows, bentStep W f x b L j

namespace Charged
variable (z : Charged s W f)
include z

theorem bent_allow (a : 0 < x.rows) (b : Answer) (L j : ℕ) : 1 ≤ bentStep W f x b L j := by
  unfold bentStep
  apply le_add_of_nonneg_right
  apply mul_nonneg _ (zero_le_one.trans (z.one a))
  unfold bentSpend
  split
  · exact le_rfl
  · exact zero_le_one.trans (bent_pos _ _ _ _ _)

theorem startBent (a : 0 < x.rows) (b : Answer) (L : ℕ) : W x ≤ bentBill W f x b L :=
  le_add_of_nonneg_right (sum_nonneg (fun i _ => zero_le_one.trans (z.bent_allow a b L i)))

theorem pays_bent {H : ℝ} (h₀ : 0 < H) (v : Valid (x,b)) (a : 0 < x.rows) (L : ℕ) :
    ∃ q t, Stage (f.capacity x.rows) x b L x.rows (path f x b L x.rows) q t ∧
      bentBill W f x b L ≤ (2 + 2*(f.capacity x.rows:ℝ) + q + q*(1+H) + t / (Real.sqrt x.rows * H)) * W x := by
  obtain ⟨q,t,y,h⟩ := bent_travel h₀ v a f L x.rows
  refine ⟨q,t,y,?_⟩
  have g : (2:ℝ) + bentLedger H (f.capacity x.rows) x.rows (path f x b L x.rows) q t ≤ (2 + 2*(f.capacity x.rows:ℝ) + q + q*(1+H) + t / (Real.sqrt x.rows * H)) := by
    unfold bentLedger
    split <;> linarith [Nat.cast_nonneg (α := ℝ) (f.capacity x.rows)]
  have k := mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl h).trans g) (zero_le_one.trans (z.one a))
  unfold bentBill bentStep
  rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith [z.rows a]

theorem bent_le (a : 0 < x.rows) (b : Answer) (L : ℕ) :
    bentBill W f x b L ≤ billLoop W f x b L := by
  refine add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (z.one a))
  unfold bentSpend spend bentUse usage
  split
  · exact le_rfl
  apply add_le_add le_rfl
  split
  · exact le_rfl
  exact min_le_left _ _

end Charged

end

/-! Select the update from the measured fragment only after the exit test. -/
namespace Charged
variable (z : Charged s W f)

section

include z

theorem offer_bent (M : 2 < s) (x : I → Input F) (b : I → Answer) (L : I → ℕ) (u : I → Answer)
    (y : I → Fragment) (o : ∀ i, Offers (f.capacity (x i).rows) (x i) (u i) (y i)) (p : ∀ i, 0 < (x i).rows)
    (le : ∀ i, bentUse (f.capacity (x i).rows) (x i) (b i) (L i) (y i) * W (x i) ≤ Z i) :
    Paid F (fun i => (x i,b i,L i,u i,Swap.data (x i) (u i),y i))
      (fun i => encode (x i) (offer (x i) (b i) (L i) (u i) (y i))) Z := by
  have c (i) : W (x i) ≤ Z i :=
    (le_mul_of_one_le_left (zero_le_one.trans (z.one (p i))) (bent_pos _ _ _ _ _)).trans (le i)
  have h : Budget Z := fun i => (z.one (p i)).trans (c i)
  let a := fun i => (x i,b i,L i,u i,Swap.data (x i) (u i),y i)
  have t := Paid.input (F := F) (T := Z) (a := a)
  have d := t.snd.snd
  have v := d.snd.snd.snd
  have w := (t.fst.fst.snd.pair (t.snd.fst.fst.pair v.snd.snd.fst)).seq
    (paid_delta x b (fun i => (y i).2.2) h (fun i => (z.pairs (p i)).trans (c i)))
  have g := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have j := (v.fst.pair (d.fst.pair w)).thenFixed
    ((g.fst.eq (.num 0)).either (g.snd.fst.atMost g.snd.snd)) h
  let yes := fun i => halt (x i) (b i) (L i) (y i)
  apply Paid.split (p := yes) h j
  · let D := {i // yes i = true}
    have k := (Fixed.bit (F := F) true).paid a h
    have r := ((k.pair (d.snd.fst.pair v.snd.snd)).pair d.snd.snd.fst).pull
      (fun i : D => i.val)
    apply r.congr
    intro i;rw [offer,ite_eq_left i.property];rfl
  · let D := {i // yes i ≠ true}
    have r (i : D) :
        bend (x i).rows (width (y i))*W (x i) ≤ Z i.val := by
      have q := le i.val
      unfold bentUse at q
      rw [ite_eq_right i.property] at q
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (zero_le_one.trans (z.one (p i)))).trans q
    have next := ((t.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair v))).pull
      (fun i : D => i.val)).seq
      (z.paid_bent (I := D) M (fun i => h i.val) (fun i => x i) (fun i => u i) (fun i => y i)
        (fun i => b i) (fun i => L i) (fun i => o i) (fun i => i.property) (fun i => p i) r)
    have k := (Fixed.bit (F := F) false).paid a h
    have m := (k.pair (v.snd.snd.pair v.snd.snd)).pull (fun i : D => i.val)
    apply (m.pair next).congr
    intro i;rw [offer,ite_eq_right i.property];rfl

end

/-! One visited search state pays its proposal and the actual branch. -/
section

include z

theorem step_bent (M : 2 < s) (x : I → Input F) (b : I → Answer) (L j : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => (x i,b i,L i,encode (x i) (path f (x i) (b i) (L i) (j i))))
      (fun i => encode (x i) (path f (x i) (b i) (L i) (j i+1)))
      (fun i => bentStep W f (x i) (b i) (L i) (j i)) := by
  let d := fun i => path f (x i) (b i) (L i) (j i)
  let a := fun i => (x i,b i,L i,encode (x i) (d i))
  let T := fun i => bentStep W f (x i) (b i) (L i) (j i)
  have h : Budget T := fun i => z.bent_allow (p i) _ _ _
  have g := Paid.input (T := T) (F := F) (a := a)
  have u := g.snd.snd.snd
  apply Paid.split (p := fun i => (d i).1) h u.fst.fst
  · apply (u.pull (fun i : {i // (d i).1 = true} => i.val)).congr
    intro i
    change encode (x i) (d i) = encode (x i) (step f (x i) (b i) (L i) (d i))
    rw [step,ite_eq_left i.property]
  · let D := {i // (d i).1 ≠ true}
    let c : D → Answer := fun i => (d i).2.1
    let y : D → Fragment := fun i => f.run (x i,c i)
    have w (i : D) : Valid (x i,c i) := by
      obtain ⟨_,_,e,_⟩ := bent_travel (H:=1) (by norm_num) (v i) (p i) f (L i) (j i)
      exact e.valid
    have l (i : D) : bentUse (f.capacity (x i).rows) (x i) (b i) (L i) (y i)*W (x i) ≤ T i.val := by
      unfold T bentStep bentSpend
      rw [ite_eq_right i.property]
      exact le_add_of_nonneg_left zero_le_one
    have r (i : D) : price (f.capacity (x i).rows) W (x i,c i) (y i) ≤ T i.val :=
      (mul_le_mul_of_nonneg_right (bent_ge _ _ _ _ _) (zero_le_one.trans (z.one (p i)))).trans (l i)
    have m := g.pull (fun i : D => i.val)
    have k := m.snd.snd.snd
    have q := k.fst.snd.fst
    have run := ((m.fst.pair q).pair k.snd).seq
      (z.paid (fun i : D => x i) c w (fun i => p i) r)
    have inp := m.fst.pair (m.snd.fst.pair (m.snd.snd.fst.pair
      (q.pair (k.snd.pair run))))
    apply (inp.seq (z.offer_bent M (fun i : D => x i) (fun i => b i) (fun i => L i) c y
      (fun i => f.gives _ _ (p i) (w i)) (fun i => p i) l)).congr
    intro i
    change _ = encode (x i) (step f (x i) (b i) (L i) (d i))
    rw [step,ite_eq_right i.property]

end

/-! Compile the complete run using the same deterministic ordinary service. -/
section

include z

theorem loop_bent (M : 2 < s) (x : I → Input F) (b : I → Answer) (L : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => (entry (x i,b i),L i)) (fun i => output f (x i) (b i) (L i))
      (fun i => bentBill W f (x i) (b i) (L i)) := by
  let a := fun i => (entry (x i,b i),L i)
  let T := fun i => bentBill W f (x i) (b i) (L i)
  let U := fun i => bentStep W f (x i) (b i) (L i)
  let n := fun i => (x i).rows
  let state := fun i j => encode (x i) (path f (x i) (b i) (L i) j)
  have h : Budget T := fun i => (z.one (p i)).trans (z.startBent (p i) _ _)
  have input := Paid.input (F := F) (T := T) (a := a)
  have y := input.fst.fst
  have k := (Fixed.bit (F := F) false).paid a h
  have e := (k.pair (y.snd.pair y.snd)).pair input.fst.snd
  have total (i : I) : ∑ j ∈ range (n i), U i j ≤ ((1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (zero_le_one.trans (z.one (p i)))
  have out : Paid F a (fun i => state i (n i)) T := by
    apply Paid.amortized (s := state) (U := U) (n := n) h
      (fun i j _ => z.bent_allow (p i) _ _ _) 1 total y.fst.fst.fst e
    have m := Paid.input (T := fun j : Tick n => U j.1 j.2.val) (F := F)
      (a := fun j : Tick n => ((a j.1,j.2.val),state j.1 j.2.val))
    have g := m.fst.fst.fst.fst
    exact (g.fst.pair (g.snd.pair (m.fst.fst.snd.pair m.snd))).seq
      (z.step_bent M (I := Tick n) (fun j => x j.1) (fun j => b j.1) (fun j => L j.1)
        (fun j => j.2.val) (fun j => v j.1) (fun j => p j.1))
  exact out.fst.snd.snd

end

end Charged

end

end Route

end NR53.Ordinary
