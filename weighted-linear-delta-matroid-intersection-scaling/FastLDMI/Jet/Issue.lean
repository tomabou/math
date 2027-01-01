import FastLDMI.Jet.Paint

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


open Pulse

def arity {α : Type} (D : List α) := Pulse.roll D Pulse.ref 0 (fun _ j => plus j 1)

theorem arity_ok {α : Type} (D : List α) :
    (arity D).val = D.length ∧ (arity D).time ≤ 3+10*D.length := by
  induction D with
  | nil => simp [arity,roll]
  | cons z D ih =>
    unfold arity at *
    rw [roll,List.length_cons]
    simp only [plus,ref_time] at ih ⊢;omega

/-- Pay for every visit to the tail, every bucket and every record. -/
def issue (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ) :
    ℕ → List (Rod V K) → Pulse (List (Band V K))
  | _,[] => do let _ ← ref false;ref []
  | l,z::D => do
    let _ ← ref true
    let x ← ref z
    let y ← ref D
    let n ← arity y
    let k ← low l n
    let b ← paint s h q a x k
    let j ← plus l 1
    let r ← issue s h q a j D
    cons b r

theorem issue_ok :
    (issue s h q a l D).val = publish s h q a l D ∧
    (issue s h q a l D).time ≤ 200*(D.length+1)^2 := by
  induction D generalizing l with
  | nil => simp [issue,publish]
  | cons z D ih =>
    obtain ⟨i,j⟩ := ih (l:=l+1)
    obtain ⟨c,t⟩ := arity_ok D
    have y := paint_le (s:=s) (h:=h) (q:=q) (a:=a) (z:=z) (l:=min l D.length)
    rw [issue,publish,List.length_cons]
    simp only [bind_val,bind_time,ref_val,ref_time,low,plus,Pulse.cons,c,paint_val,i,true_and]
    ring_nf at j ⊢
    omega

def value (D : List (Rod V K)) (src : ℕ → K) (i : V) :=
  (D.map fun z => z.coeff i * src z.key).sum

theorem offset_eq (t : M.bands = publish s h q a l D) (src : ℕ → K) (i : V) :
    offset M src i = value D src i := by
  rw [offset,t,value]
  clear t
  induction D generalizing l with
  | nil => rfl
  | cons z D ih =>
    rw [publish,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      (item_fields _ _ _ _ _ _).2.1,(item_fields _ _ _ _ _ _).2.2,ih]


end
end FastLDMI.Jet
