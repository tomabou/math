import NR53.RatioEquation
import NR53.RatioRun
import NR53.ReelFold

/-! Every algebraic component edit uses a bounded number of scalar operations and array reads or writes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ratio
open Finset
variable {F X V : Type} [Field F] [DecidableEq F] {i j k n d r : ℕ}
    {U : Finset ℕ} {I : Type*} {T : I → ℝ}

theorem fixed_start : Fixed F (fun _ : X => start F) :=
  ((Fixed.num 0).empty.pair ((Fixed.num 0).empty.pair (Fixed.num 0).empty)).pair
    ((Fixed.lit 1).empty.pair (Fixed.bit false).empty)

theorem fixed_join {s : X → State F} {i j : X → ℕ} {a : X → F}
    (t : Fixed F s) (u : Fixed F i) (v : Fixed F j) (c : Fixed F a) :
    Fixed F (fun x => join (s x) (i x) (j x) (a x)) :=
  (Union.fixed_link t.fst u v (Union.fixed_key t.fst u)).pair
    ((t.snd.fst.put v c).pair t.snd.snd)

theorem fixed_one {s : X → State F} {i : X → ℕ} {a : X → F}
    (t : Fixed F s) (u : Fixed F i) (c : Fixed F a) :
    Fixed F (fun x => one (s x) (i x) (a x)) :=
  c.isZero.by_test ((Fixed.bit false).pair t)
    ((Fixed.bit true).pair (t.fst.pair (t.snd.fst.pair (t.snd.snd.put u (.bit true)))))

theorem minus {a : X → F} (p : Fixed F a) : Fixed F (fun x => -a x) :=
  ((Fixed.lit 0).sub p).congr fun _ => zero_sub _

theorem fixed_solve {s : X → State F} {i j : X → ℕ} {a b : X → F}
    (t : Fixed F s) (u : Fixed F i) (v : Fixed F j) (c : Fixed F a) (d : Fixed F b) :
    Fixed F (fun x => solve (s x) (i x) (j x) (a x) (b x)) :=
  (u.eq v).by_test (fixed_one t u (c.add d))
    (c.isZero.by_test (fixed_one t v d) (d.isZero.by_test (fixed_one t u c)
      (((Union.fixed_mass t.fst u).lt (Union.fixed_mass t.fst v)).by_test
        ((Fixed.bit true).pair (fixed_join t v u ((minus d).div c)))
        ((Fixed.bit true).pair (fixed_join t u v ((minus c).div d))))))

theorem fixed_action {s : X → State F} {p : X → Cell F} (a : Fixed F s) (b : Fixed F p) :
    Fixed F (fun x => action (s x) (p x)) := by
  let t := Union.fixed_up a.fst b.fst
  exact t.pair ((b.fst.eq t).by_test b.snd (b.snd.mul (a.snd.fst.get b.fst)))

theorem paid_walk {x : I → X} {s : I → State F} {n i : I → ℕ}
    (a : Paid F x s T) (b : Paid F x n T) (c : Paid F x i T)
    (l : Budget T) (h : ∀ j, (n j:ℝ) ≤ T j) :
    Paid F x (fun j => walk (s j) (n j) (i j)) T := by
  let u := Fixed.var (F := F) (X := State F × ℕ × ℕ)
  let v := Fixed.var (F := F) (X := ((State F × ℕ × ℕ) × ℕ) × Cell F)
  exact (a.pair (b.pair c)).seq
    (u.snd.fst.payScan (u.snd.snd.pair (.lit 1)) (fixed_action v.fst.fst.fst v.snd) _ l h)

/-! The numerical test uses exactly two bounded traversals and a constant amount of field arithmetic. -/
def compute (z : (State F × Line F) × Cell F × Cell F) : Answer F :=
  let i := z.2.1
  let j := z.2.2
  let s := z.1.1
  solve s i.1 j.1 (z.1.2.1.2*(if s.2.2 i.1 then 0 else i.2))
    (z.1.2.2.2*(if s.2.2 j.1 then 0 else j.2))

theorem fixed_compute : Fixed F (compute (F := F)) := by
  let z := Fixed.var (F := F) (X := (State F × Line F) × Cell F × Cell F)
  let s := z.fst.fst
  let i := z.snd.fst
  let j := z.snd.snd
  let a := (s.snd.snd.get i.fst).branch (.lit 0) i.snd
  let b := (s.snd.snd.get j.fst).branch (.lit 0) j.snd
  exact fixed_solve s i.fst j.fst (z.fst.snd.fst.snd.mul a) (z.fst.snd.snd.snd.mul b)

theorem paid_insert {x : I → X} {s : I → State F} {n : I → ℕ} {a : I → Line F}
    (h : Paid F x s T) (b : Paid F x n T) (e : Paid F x a T)
    (l : Budget T) (c : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F x (fun i => insert (s i) (n i) (a i)) T := by
  have j := (paid_walk h b e.fst.fst l c).pair (paid_walk h b e.snd.fst l c)
  apply (((h.pair e).pair j).thenFixed fixed_compute l).congr
  intro i
  simp only [compute,insert,coeff,walk_head]

/-! Charged basis selection for an arbitrary list of payload records. Only two scalar coordinates per record need to be exposed. -/
section
open Reel
variable {D : I → Type} (l : ∀ i, List (D i)) (f : ∀ i, D i → Line F)
    (e : ∀ i, D i → X) (x : X)

abbrev Work (F X : Type) := State F × Data X
abbrev Raw (X : Type) := ℕ × Data X
def input (i : I) := Reel.image x (e i) (l i)
def init (i : I) : Raw X := (depth (l i).length,input l e x i)
def rate (i : I) := bill (l i).length
def currentState (i : I) (v : List (D i)) : Work F X :=
  let a := run (depth (l i).length) (f i) v
  (a.1,Reel.image x (e i) a.2)
def source (j : Place l) :=
  (init l e x j.1,e j.1 (Reel.current j),currentState l f e x j.1 (back j))

theorem enough : Budget (rate l) := fun _ => budget _

def save (z : Answer F × X × Work F X) : Work F X :=
  (z.1.2,if z.1.1 then push z.2.1 z.2.2.2 else z.2.2.2)

theorem fixed_save : Fixed F (save (X := X) (F := F)) := by
  let z := Fixed.var (F := F) (X := Answer F × X × Work F X)
  exact z.fst.snd.pair
    (z.fst.fst.branch (fixed_push z.snd.fst z.snd.snd.snd) z.snd.snd.snd)

variable {read : X → Line F}

theorem paid_each (c : Fixed F read) (h : ∀ i v, v ∈ l i → read (e i v) = f i v) :
    Paid F (source l f e x)
      (fun j => currentState l f e x j.1 (Reel.current j::back j))
      (fun j => (depth (l j.1).length:ℝ)) := by
  let a := fun j : Place l => (depth (l j.1).length:ℝ)
  have b : Budget a := fun _ => low _
  have p := (Fixed.var (F := F) (X := Raw X × X × Work F X)).snd.fst.seq c
  have q : Paid F (source l f e x) (fun j => f j.1 (Reel.current j)) a :=
    (p.paid _ b).congr (fun j => h _ _ (current_mem j))
  have t := paid_insert Paid.input.snd.snd.fst Paid.input.fst.fst q b (fun _ => le_rfl)
  apply ((t.pair Paid.input.snd).thenFixed fixed_save b).congr
  intro j
  simp only [save,source,init,currentState,run,List.foldr_cons,step]
  split <;> rename_i h' <;> simp [image_cons,h']

theorem paid_basis (zero : Fixed F (fun _ : Raw X => x))
    (c : Fixed F read) (h : ∀ i v, v ∈ l i → read (e i v) = f i v) :
    Paid F (input l e x) (fun i => Reel.image x (e i) (basis (f i) (l i))) (rate l) := by
  have u : Paid F (input l e x) (init l e x) (rate l) :=
    (Paid.input.fst.seq (paid_depth (F := F) (fun i => (l i).length))).pair Paid.input
  have r : Paid F (init l e x) (fun i => currentState l f e x i (l i)) (rate l) := by
    refine Reel.fold (l := l) (r := currentState l f e x) (f := e) (d := fun _ => x)
      (U := fun i _ => (depth (l i).length:ℝ)) (enough l) (fun _ _ _ => low _)
      1 ?_ Paid.input.snd ?_ (paid_each l f e x c h)
    · intro i
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,rate,bill,Nat.cast_one,one_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    · apply ((fixed_start.pair (fixed_nil zero)).paid _ (enough l)).congr
      intro i
      simp [currentState,run]
  exact u.seq r.snd

end

end NR53.Ratio
