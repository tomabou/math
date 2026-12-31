import NR53.SealKeys
import NR53.SealPrepare
import NR53.SealFill

/-! Counting, descent, filling the command tape and every lookup of an insertion point are charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log.Renew
open Finset PriorityTree
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict)
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {μ : Fin n → ℕ} {l : Fin n} {w : ℕ}
variable {d : ℕ × Mem ℕ} {B₀ : Board} {m : ℕ}

def directoryCost (z : Job) := scanBill z.1.1 z.2.1
def readyCost (z : (ℕ × Style) × Board) := scanBill z.1.1 (population z.1.1 z.2)

theorem fixed_blank : Fixed F (fun _ : X => blank) :=
  let b := Fixed.bit (F:=F) (X:=X) false
  let z := Fixed.num (F:=F) (X:=X) 0
  (b.pair z).pair (b.pair (b.pair z))

theorem fixed_render {s : X → Style} {i : X → ℕ} (a : Fixed F s) (b : Fixed F i) :
    Fixed F (fun x => render (s x) (i x)) :=
  a.fst.branch (((Fixed.bit true).pair b).pair
    ((b.lt a.snd.fst).pair ((Fixed.bit true).pair (a.snd.snd.get b))))
    (((Fixed.bit false).pair b).pair ((Fixed.bit false).pair ((Fixed.bit false).pair (Fixed.num 0))))

set_option maxHeartbeats 600000 in
theorem paid_issue (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun z : (ℕ × Style) × Board => issue z.1.1 z.1.2 z.2)
      (fun z => (readyCost z:ℝ)) := by
  let Y := (ℕ × Style) × Board
  let k := fun z : Y => population z.1.1 z.2
  let p := fun z : Y => z.1.1
  have h := scan_pos p k
  have a := access_budget p
  have w := Fixed.var (F:=F) (X:=Y)
  have b : Fixed F k := ((w.snd.get w.fst.fst).get (.num 0)).snd.snd.fst
  refine (b.paid id h).pair (Paid.tabulate (n:=k)
    (f:=fun z i => render z.1.2 (selectAt z.2 z.1.1 0 i))
    h a 1 (fun z => by rw [Nat.cast_one,one_mul];exact work_le ..)
    (b.paid id h) (fixed_blank.paid id h) ?_)
  have f := Fixed.var (F:=F) (X:=Y × ℕ)
  have y := access_budget (fun j : Tick k => p j.1)
  have e := paid_select (e₀:=fun j : Tick k => (j.1,j.2.val))
    f.fst.snd f.fst.fst.fst (.num 0) f.snd y (fun j => access_ge _)
  exact ((f.fst.fst.snd.paid _ y).pair e).thenFixed (fixed_render Fixed.left Fixed.right) y

/-! Compose sparse preprocessing with execution. The cost argument uses the actual emitted length and the evolving tree, with no input edit script. -/
theorem paid_write {z : I → Job} {es : I → List Edit}
    (h : ∀ i, write (z i) = record (es i)) (l : ∀ i, (es i).length ≤ (z i).2.1) :
    Paid F z (fun i => record (es i)) (fun i => (directoryCost (z i):ℝ)) := by
  let b := fun i => ((z i).1,gather (z i).1.1 (z i).2)
  have u (i) : (readyCost (b i):ℝ) ≤ (directoryCost (z i):ℝ) := by
    have r := congrArg Prod.fst (h i)
    change population (z i).1.1 (gather (z i).1.1 (z i).2) = (es i).length at r
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right (access (z i).1.1)
      (Nat.succ_le_succ (r.trans_le (l i))))
  have a := ((paid_gather F).pull z)
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => (directoryCost (z i):ℝ))
  exact ((v.fst.pair a).seq (((paid_issue F).pull b).mono u)).congr h

abbrev Batch := (ℕ × Book) × Job
def scene (z : Batch) (es : List Edit) : Scene := (((z.2.1.1,z.1.1),z.1.2),es)
def tariff (z : Batch) (es : List Edit) := directoryCost z.2 + total (scene z es)

theorem dispatch {z : I → Batch} {es : I → List Edit}
    (h : ∀ i, write (z i).2 = record (es i)) (l : ∀ i, (es i).length ≤ (z i).2.2.1) :
    Paid F z (fun i => finish (scene (z i) (es i))) (fun i => (tariff (z i) (es i):ℝ)) := by
  let T := fun i => (tariff (z i) (es i):ℝ)
  let a := fun i => scene (z i) (es i)
  have v := Paid.input (F:=F) (a:=z) (T:=T)
  have r := v.snd.seq ((paid_write (F:=F) (z:=fun i => (z i).2) h l).mono
    fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
  have b : Paid F z (fun i => argument (a i)) T :=
    (((v.snd.fst.fst.pair v.fst.fst).pair v.fst.snd).pair r)
  exact b.seq (((script_program F).pull a).mono fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))

/-! A single program for any input height, queue, style and tree. Both output and cost come from its unique execution. -/
def Works (p : Code F Batch Book) (C : ℕ) :=
  ∀ z : Batch, ∀ es : List Edit,
    write z.2 = record es → es.length ≤ z.2.2.1 →
    (p.run z).1 = finish (scene z es) ∧ (p.run z).2 ≤ C * tariff z es

theorem program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F Batch Book) (C : ℕ), Works p C := by
  let Q := {b : Batch × List Edit // write b.1.2 = record b.2 ∧ b.2.length ≤ b.1.2.2.1}
  obtain ⟨p,C,h⟩ := dispatch (F:=F) (z:=fun x : Q => x.val.1) (es:=fun x => x.val.2)
    (fun i => i.property.1) (fun i => i.property.2)
  refine ⟨p,C,fun z es q l => ?_⟩
  have a := h ⟨(z,es),q,l⟩
  exact ⟨a.1,by exact_mod_cast (show ((p.run z).2:ℝ) ≤ C*(tariff z es:ℝ) from a.2)⟩

/-! Two sparse queues are executed on the same tree. The output of the first program is the sole input book to the second. -/
section

abbrev Tasks := Batch × Job
def chain (p : Code F Batch Book) : Code F Tasks Book :=
  .seq (.pair (.pair (.seq .fst (.seq .fst .fst)) (.seq .fst p)) .snd) p

def tasks (H n m : ℕ) (t : Book) (g : Mem ℕ) (r a : Queue) : Tasks :=
  (((n,t),(H,false,m,g),r),(H,true,m,g),a)
def bill (H r a : ℕ) := scanBill H r + (scanBill H a + 2)

variable {p : Code F Batch Book} {C : ℕ} {g : Mem ℕ} {r₀ a₀ : Queue}
  {I₀ : Finset (Fin n)}

theorem Works.both (f : Works p C)
    (e : n ≤ 2^H) (b : ∀ i, σ i = decide (i.val < m))
    (r : ids r₀ = axes A) (a : ids a₀ = axes I₀) (t : Book) (g : Mem ℕ) :
    let v := (sorted A).map withdrawal
    let w := (sorted I₀).map (deposit σ (fun i => g i.val))
    let o := state H n t v
    let q := (chain p).run (tasks H n m t g r₀ a₀)
    q.1 = state H n o w ∧ q.2 ≤ C * (bill H r₀.1 a₀.1 + spent H n t v + spent H n o w) := by
  let v := (sorted A).map withdrawal
  let w := (sorted I₀).map (deposit σ (fun i => g i.val))
  let o := state H n t v
  obtain ⟨l,z⟩ := f ((n,t),(H,false,m,g),r₀) v (removals e r m g)
    (by unfold v;rw [List.length_map,length_sorted];exact ids_card r)
  obtain ⟨q,u⟩ := f ((n,o),(H,true,m,g),a₀) w (additions e a b (fun _ _ => rfl))
    (by unfold w;rw [List.length_map,length_sorted];exact ids_card a)
  change (p.run ((n,t),(H,false,m,g),r₀)).1 = o at l
  dsimp only [chain,tasks,Code.run]
  rw [l]
  refine ⟨q,?_⟩
  simp only [zero_add,add_zero]
  refine (Nat.add_le_add z u).trans_eq ?_
  simp only [tariff,directoryCost,total,scene,bill,o,v,w]
  ring

end

/-! The queue-length bound pays for duplicates, old-key removal, command construction and the amortized number of insertions. -/
def amount (H r a : ℕ) := 5*(r+a+1)*perInsert H

theorem amount_bound {v₁ v₂ W V r a s c : ℕ}
    (b : v₁ ≤ r*access H) (j : v₂ + W ≤ a*perInsert H + V)
    (y : s ≤ c * (bill H r a + v₁ + v₂)) :
    s + c*W ≤ c * (amount H r a + V) := by
  have m := access_le H
  have t : 1 ≤ access H := Nat.succ_pos _
  have w := Nat.mul_le_mul_right (access H) (show r+1 + (a+1) + r + 2 ≤ 4*(r+a+1) by omega)
  have q := Nat.mul_le_mul_left (4*(r+a+1)) m
  have g : bill H r a + v₁ + v₂ + W ≤ amount H r a + V := by
    unfold bill scanBill amount
    nlinarith only [w,q,t,b,j,show 0 ≤ (r+1)*perInsert H from Nat.zero_le _]
  have f := Nat.mul_le_mul_left c g
  rw [mul_add c _ W] at f
  exact (Nat.add_le_add_right y _).trans f

theorem trim (h : Shows H S t σ E ρ) (z : K ⊆ E) (u : ∀ i ∈ K, ρ i = τ i) :
    let d := (sorted (E \ K)).map withdrawal
    let v := state H n t d
    Marked H S v σ E ρ (handle t) K τ ∧ v.1.2 = t.1.2 ∧
      spent H n t d = #(E \ K)*access H := by
  have y := clear h.keep_marks (sorted (E \ K)) (nodup _) (by rw [sorted_set]; exact sdiff_subset)
  have r : E \ (E \ K) = K := by
    ext i; simp only [mem_sdiff]
    specialize @z i
    tauto
  rw [sorted_set,r,length_sorted] at y
  exact ⟨y.1.change u,y.2⟩

/-! The same code accepts arbitrary event queues, including repeated addresses. Correctness uses surviving boundaries and the final relative order only. -/
section
variable {p : Code F Batch Book} {C : ℕ} {g : Mem ℕ} {r₀ a₀ : Queue}
  {I₀ : Finset (Fin n)}

theorem Works.refresh (f : Works p C)
    (e : n ≤ 2^H) (b : ∀ i, σ i = decide (i.val < m))
    (r : ids r₀ = axes (E \ K)) (a : ids a₀ = axes I₀)
    (h : Shows H S t σ E ρ) (z : K ⊆ E) (u : ∀ i ∈ K, ρ i = τ i)
    (q : Aim E ρ τ (fun i => g i.val) K (sorted I₀) (handle t))
    (l : t.1.2 + #I₀ ≤ limit H) :
    let y := (chain p).run (tasks H n m t g r₀ a₀)
    ∃ U, Shows H U y.1 σ (K ∪ I₀) τ ∧ y.1.1.2 = t.1.2 + #I₀ ∧
      y.2 + C*prepay H U ≤ C*(amount H r₀.1 a₀.1 + prepay H S) := by
  obtain ⟨d,s,w⟩ := trim h z u
  obtain ⟨U,j,k,v⟩ := fill d q (by rw [s,length_sorted]; exact l)
  rw [sorted_set] at j
  rw [s,length_sorted] at k
  rw [length_sorted] at v
  obtain ⟨l',b'⟩ := f.both e b r a t g
  refine ⟨U,?_,?_,?_⟩
  · rw [l']; exact j.live
  · rw [l']; exact k
  exact amount_bound (w.trans_le (Nat.mul_le_mul_right _ (ids_card r)))
    (v.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ids_card a)) _)) b'

end

end NR53.OrderTree.Log.Renew
