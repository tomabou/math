import NR53.TournamentNode

/-! A node update uses only a fixed number of single reads, writes, comparisons and index arithmetic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.PriorityTree
open Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n j k q l i m b v : ℕ} {s t : Finset ℕ} {a : Mem ℕ} {ι : Type*}

section
variable {X : Type}

theorem fixed_empty : Fixed F (fun _ : X => empty) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  exact ((z.pair z).pair z).pair (z.pair (z.pair z))

theorem fixed_max {j k : X → ℕ} (a : Fixed F j) (b : Fixed F k) :
    Fixed F (fun x => max (j x) (k x)) := by
  apply ((a.lt b).branch b a).congr
  intro x
  by_cases y : j x < k x
  · simp [y,max_eq_right y.le]
  simp [y,max_eq_left (le_of_not_gt y)]

theorem fixed_single {i v : X → ℕ} (a : Fixed F i) (b : Fixed F v) :
    Fixed F (fun x => single (i x) (v x)) :=
  (b.eq (.num 0)).branch fixed_empty (((b.pair a).pair (.num 1)).pair
    (a.pair ((Fixed.num 1).pair a)))

theorem fixed_join {x y : X → Item} (u : Fixed F x) (v : Fixed F y) :
    Fixed F (fun w => join (x w) (y w)) := by
  have b := u.fst.fst.fst
  have c := v.fst.fst.fst
  have h := (c.lt b).branch v.fst ((b.lt c).branch u.fst
    (u.fst.fst.pair (u.fst.snd.inc v.fst.snd)))
  have s := u.snd.snd.fst.inc v.snd.snd.fst
  have f := u.snd.snd.snd.inc v.snd.snd.snd
  exact (b.eq (.num 0)).branch v ((c.eq (.num 0)).branch u
    (h.pair ((fixed_max u.snd.fst v.snd.fst).pair (s.pair f))))

end

/-! Logarithmic cost including the computation of the depth. Reading the root uses a single pair of array reads after that computation. -/
section
variable {X : Type} {T : ι → ℝ} {N : X → ℕ} {B : X → Board} {i₀ v₀ : X → ℕ}

theorem fixed_clear : Fixed F (fun _ : X => clear) :=
  fixed_empty.empty.empty

theorem fixed_rise : Fixed F (fun t : (X × ℕ) × ℕ × Board => rise t.1.2 t.2) := by
  have u := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ × Board)
  have p := u.snd.fst.quot (.num 2)
  have i := (Fixed.num 2).times p
  have a := u.snd.snd.get u.fst.snd
  have j := u.fst.snd.inc (.num 1)
  have v := fixed_join (a.get i) (a.get (i.inc (.num 1)))
  exact p.pair (u.snd.snd.put j ((u.snd.snd.get j).put p v))

theorem paid_depth (c : Fixed F N) (a : ι → X) (h : Budget T)
    (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => Bisect.depth (N (a i))) T :=
  ((c.asInt.paid a h).seq (paid_log F _ h g)).thenFixed (Fixed.var.inc (.num 1)) h

theorem paid_top (c : Fixed F N) (b : Fixed F B) (a : ι → X) (h : Budget T)
    (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => top (N (a i)) (B (a i))) T :=
  ((b.paid a h).pair (paid_depth c a h g)).thenFixed
    ((Fixed.var.fst.get Fixed.var.snd).get (.num 0)) h

theorem paid_update (c : Fixed F N) (b : Fixed F B)
    (x : Fixed F i₀) (y : Fixed F v₀) (a : ι → X) (h : Budget T)
    (g : ∀ i, (logFactor (N (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => update (N (a i)) (B (a i)) (i₀ (a i)) (v₀ (a i))) T := by
  let s := fun i => path (B (a i)) (i₀ (a i)) (v₀ (a i))
  let n := fun i => Bisect.depth (N (a i))
  have f := x.pair (b.put (.num 0) ((b.get (.num 0)).put x (fixed_single x y)))
  suffices Paid F a (fun i => s i (n i)) T from this.snd
  apply Paid.loop (s:=s) (n:=n) h (U:=fun _ => 1) (fun _ => le_rfl) 2 _
    (paid_depth c a h g) (f.paid a h)
  · exact fixed_rise.paid (fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)) (fun _ => le_rfl)
  · intro i
    simp only [n,Bisect.depth,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_one]
    linarith [h i,g i]

end

end NR53.PriorityTree
