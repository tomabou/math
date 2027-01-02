import NR15.Scan.Live

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

def take (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (j i : ℕ) : Bool :=
  if x.2.1 j = h then keep x σ i else true

def batch (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (j : ℕ) :=
  enumerate (take x h σ j) (Front.width x j)

def sparse (s : Ids) (z : Front.Job F) : Info :=
  (run s 0 (prefer (collides z) (priority z)),
    run s (fun _ => 0) (fun j a => if collides z j then store a (key z j) (j+1) else a),
    run s (fun _ => 0) (fun j a => if !(decide (signal z j = 0)) then
      store a (z.1.1.2.1 j) (j+1) else a))

def partialInfo (h : ℕ) (σ : Mem ℕ) (z : Front.Job F) :=
  sparse (batch z.1.1 h σ (point z)) z

theorem Fit.dropped (g : Fit x h σ) (w : take x h σ j i = false) :
    x.2.1 i = x.2.1 j := by
  unfold take at w
  split at w
  · exact (g.skip i w).trans (by assumption : x.2.1 j = h).symm
  contradiction

theorem Fit.ignore (g : Fit z.1.1 h σ) (w : take z.1.1 h σ (point z) i = false) :
    collides z i = false := by
  simp [collides,key,atOld,Front.lookup,g.dropped w]

theorem Fit.partial (g : Fit z.1.1 h σ) :
    (partialInfo h σ z).1 = (info z).1 ∧
    (partialInfo h σ z).2.1 = (info z).2.1 := by
  constructor
  · apply agrees
    intro i _ b t
    simp [prefer,g.ignore b]
  refine agrees (r:=take z.1.1 h σ (point z)) (n:=size z) (e:=fun _ => (0:ℕ)) (f:=fun j (a : Mem ℕ) => if collides z j then store a (key z j) (j+1) else a) ?_
  intro i _ b t
  simp [g.ignore b]

theorem Fit.hits (g : Fit z.1.1 h σ) (j : ℕ)
    (b : z.1.1.2.1 j ≠ z.1.1.2.1 (point z)) :
    (partialInfo h σ z).2.2 (z.1.1.2.1 j) = (info z).2.2 (z.1.1.2.1 j) := by
  let f := fun i (a : Mem ℕ) => if !(decide (signal z i = 0)) then
    store a (z.1.1.2.1 i) (i+1) else a
  let r := take z.1.1 h σ (point z)
  change run (enumerate r (size z)) (fun _ => 0) f _ = scan (fun _ => 0) f (size z) _
  generalize size z = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_step,scan]
    cases a : r n with
    | false =>
      have e := b.trans_eq (g.dropped a).symm
      simp only [Bool.false_eq_true,ite_false,f] at ih ⊢
      split_ifs <;> simp only [store_other _ _ e,ih]
    | true =>
      simp only [ite_true,f] at ih ⊢
      split_ifs <;> simp only [store,ih]


end NR15.Scan
