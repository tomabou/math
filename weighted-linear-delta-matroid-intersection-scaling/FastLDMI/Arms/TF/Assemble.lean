import FastLDMI.Arms.TF.Layout

/-! # Evaluating a row on all child circuits

The values of each child are emitted in the opposite order with its
cap at the beginning. A single traversal copies the concatenated list
to a dense array.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

def emitCost {A : Type} : List A → ℕ
  | [] => steps [.read,.jump]
  | _ :: xs => steps [.read,.jump,.read,.write,.jump] + emitCost xs

def load (r : V → K) : List (Entry V K) → Measured (List K)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | u :: U =>
    let x := u.api.eval r
    let t := load r U
    ⟨r u.pivot :: x.result.reverse ++ t.result,
     steps [.read,.jump,.read,.read,.read,.jump,.jump,.read,.read,.write,.jump,.jump]+
      x.time+t.time+emitCost x.result+emitCost x.result⟩

def dense (n : ℕ) (x : List K) (i : Fin n) : K :=
  (x[i.val]?).getD 0

def fill (n : ℕ) (U : List (Entry V K)) (r : V → K) : Measured (Fin n → K) :=
  let x := load r U
  ⟨dense n x.result,steps [.read,.jump,.write]+x.time+emitCost x.result⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem emitCost_eq (x : List V) : emitCost x = 2+5*x.length := by
  induction x with
  | nil => rfl
  | cons x xs ih =>
    simp only [emitCost,ih,steps,List.length_cons,List.length_nil];omega

theorem Pack.load_size (z : Pack h B c v d l U P) (r : V → K) :
    (load r U).result.length = width U := by
  induction z with
  | nil => rfl
  | cons _ g _ _ _ ih =>
    simp only [load,width,g.run,List.length_append,List.length_reverse,List.length_ofFn,
      List.length_cons,g.size,ih]

theorem Pack.load_time (z : Pack h B c v d l U P) (r : V → K) :
    (load r U).time ≤ (c+30)*width U+3 := by
  induction z with
  | nil => simp [load,steps,width]
  | @cons l U P X api m F pos _ g _ _ _ ih =>
    have y := g.time r
    rw [load,width,g.size,Nat.mul_add]
    simp only [steps,List.length_cons,List.length_nil,emitCost_eq,g.run,List.length_ofFn]
    ring_nf at *
    omega

theorem Pack.fill_time (z : Pack h B c v d 0 U P) (r : V → K) :
    (fill n U r).time ≤ (c+50)*n+15 := by
  have b := z.end_eq
  rw [zero_add] at b
  have y := z.load_time r
  simp only [fill,steps,List.length_cons,List.length_nil,emitCost_eq,z.load_size,b] at *
  ring_nf at *
  omega

end FastLDMI.Arms.TF

/-! # Correctness of packed row evaluation -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}


theorem Pack.load_at (z : Pack h B c v d l U P) (r : V → K)
    (b : l ≤ i.val) :
    (load r U).result[i.val-l]? = some (r ⬝ᵥ v i) := by
  induction z with
  | nil => omega
  | @cons l U P X api m F pos _ g y a _ ih =>
    let x := List.ofFn (fun k => r ⬝ᵥ F.arm k)
    have u : x.length = m := List.length_ofFn
    rw [load,g.run]
    change ((r X.site.pivot :: x.reverse) ++ (load r U).result)[i.val-l]? = _
    by_cases h : i.val < l+(m+1)
    · rw [List.getElem?_append_left (by simp [u];omega)]
      have ix := (y.full i).mpr ⟨b,h⟩
      rcases mem_insert.mp ix with rfl|kk
      · simp [y.cap,a.base,Site.base]
      obtain ⟨k,rfl⟩ := (y.hit _).mp kk
      have t : (pos k).val-l = (m-1-k.val)+1 := by rw [y.atSlot];omega
      rw [t,List.getElem?_cons_succ,List.getElem?_eq_getElem (by rw [List.length_reverse,u];omega),
        List.getElem_reverse,a.vec]
      have e : x.length - 1 - (m-1-k.val) = k.val := by omega
      simp only [x,List.length_ofFn] at e ⊢
      simp [e]
    rw [List.getElem?_append_right (by simp [u];omega)]
    simp only [List.length_cons,List.length_reverse,u,Nat.sub_sub]
    exact ih (by omega)

theorem Pack.fill (z : Pack h B c v d 0 U P) (r : V → K) :
    (TF.fill n U r).result = row v r := by
  ext i
  have y := z.load_at (i := i) r (Nat.zero_le _)
  rw [Nat.sub_zero] at y
  simp [TF.fill,dense,y,row]

end FastLDMI.Arms.TF

/-! # Charging the three loops of the DAG assembly

For each address obtain the owner cell and the corresponding pivot
row. Pivot rows are evaluated separately even if the address is a cap.
Each pair of addresses contributes one masked entry. Finally scan in
descending order and prepend either no terminal tag or one tag.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

def headCost := steps [.read,.jump,.read,.write,.write,.read,.jump,.jump,.read,.write,.write,
   .read,.read,.jump,.read,.jump,.read,.read,.write,.write,.jump]

def maskCost := steps [.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.write,.jump]

def setup (n : ℕ) (B : Matrix V V K) (A : Site V K) (U : List (Entry V K)) :
    Measured (Board (Fin n) K × List (Fin n × Fin n)) :=
  let M := cells n A.pivot U
  let f := fill n U A.normal
  let D := fun i => fill n U (B (M i).pivot)
  ⟨(masked M f.result (fun i => (D i).result),tags M),
   steps [.read,.read,.jump,.read,.jump,.read,.jump,.write,.write] + f.time +
    ∑ i : Fin n, (headCost + (slot A.pivot i.val 0 U).time + (D i).time + n*maskCost)⟩

theorem Pack.setup_time (z : Pack h B c v d 0 U P) (A : Site V K) :
    (setup n B A U).time ≤ (c+150)*(n+1)^2 := by
  let M := cells n A.pivot U
  let D := fun i => TF.fill n U (B (M i).pivot)
  have r := z.end_eq
  rw [zero_add] at r
  let b := 21 + 20*(n+1) + (c+50)*(n+1) + n*12
  have y (i : Fin n) : headCost + (TF.slot A.pivot i.val 0 U).time + (D i).time +
      n*maskCost ≤ b := by
    have q := slot_time A.pivot i.val 0 U
    rw [r] at q
    have g : (D i).time ≤ (c+50)*n+15 := z.fill_time (B (M i).pivot)
    unfold b
    rw [show headCost = 21 from rfl,show maskCost = 12 from rfl]
    ring_nf at g ⊢
    omega
  have g := sum_le_sum (s := univ) (fun i _ => y i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at g
  refine (Nat.add_le_add (Nat.add_le_add_left (z.fill_time A.normal) 9) g).trans ?_
  unfold b
  ring_nf
  omega

theorem Pack.setup_plan (z : Pack h B c v d 0 U P)
    (k : 2 < A.zone.card) (a : A.Active h B) (q : Slice h B A.zone (sites P)) :
    Plan h B A v d P (setup n B A U).result.1 (setup n B A U).result.2 := by
  have y : ∀ i, ∃ X ∈ P, i ∈ X.full := fun i => (z.used i).mp (Nat.zero_le _)
  have m := z.table A.pivot
  refine ⟨k,a,q,z.ready,?_,m.schedule y⟩
  simp only [setup,z.fill]
  exact m.grid z.aligned y B A v

end FastLDMI.Arms.TF
