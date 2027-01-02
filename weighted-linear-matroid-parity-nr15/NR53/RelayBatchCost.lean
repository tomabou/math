import NR53.RelayBatch

/-! No proposal table is read by the issuing logic. Cached speeds and directions suffice. The minimum branch deadline is searched once per common step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}
open Front
variable {y₀ : Cabinet F} {Y : Finset ℕ} {M : Finset (Fin n)} {A : Fin n → Prop}
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P₀ : H → FamilyOut F (Fin n)}

variable {A A' : Twin (Mem ℤ)}

variable {Y : I → X} {a₁ : X → Front.Drive F} {z₁ : X → MapData F}
  {v₁ v₂ : X → ℤ} {j₁ m₁ n₁ : X → ℕ} {b₁ : X → Bool} {D₁ : X → Cache} {Z : X → Block}

theorem point_fixed (e : Fixed F b₁) (i : Fixed F j₁) (l : Fixed F v₁) (r : Fixed F v₂) :
    Fixed F (fun x => point (b₁ x) (j₁ x) (v₁ x) (v₂ x)) := by
  have z := (Fixed.num (F:=F) (X:=X) 0).empty
  have a := l.sameInt (.int (-1))
  have y := r.sameInt (.int (-1))
  have t := a.by_test (y.by_test (.num 0) (.num 1)) (y.by_test (.num 1) (.num 0))
  exact (t.pair (e.pair (i.pair (i.inc (.num 1))))).pair
    (r.pair ((Fixed.num 0).pair (z.pair (z.pair z))))

theorem issue_fixed (m : Fixed F m₁) (n : Fixed F n₁) (k : Fixed F j₁)
    (d : Fixed F D₁) (z : Fixed F Z) :
    Fixed F (fun x => issue (m₁ x) (n₁ x) (j₁ x) (D₁ x) (Z x)) := by
  have h := k.dec m
  exact (k.lt (m.inc n)).by_test ((k.lt m).by_test
    (point_fixed (.bit true) k (d.fst.get k) (z.fst.fst.get k))
    (point_fixed (.bit false) h (d.snd.get h) (z.fst.snd.get h))) z.snd

def smallBox (a : I → Front.Drive F) (T : I → ℝ) :=
  ∀ i, (((a i).1.1.1.2+1:ℕ):ℝ) ≤ T i ∧ (((a i).1.1.1.1+1:ℕ):ℝ) ≤ T i

theorem smallBox.len (e : smallBox (a₁ ∘ Y) T) (i) :
    ((a₁ (Y i)).1.1.1.1:ℝ) ≤ T i :=
  le_trans (by exact_mod_cast Nat.le_succ _) (e i).2

theorem starter_cost (l : Fixed F a₁) (p : Budget T) (e : smallBox (a₁ ∘ Y) T) :
    Paid F Y (fun i => starter (a₁ (Y i))) T := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  have t := a.fst.seq l
  have y := (a.snd.eq t.fst.fst.fst.snd).by_test t.snd.fst (t.fst.snd.get a.snd)
  have m := l.fst.fst.fst.snd.inc (.num 1)
  exact ((m.pair (l.fst.fst.fst.fst.pair l.snd.snd.fst)).paid Y p).pair
    ((m.payTab (.int 0) y Y p (fun i => (e i).1)).pair (l.fst.snd.paid Y p))

theorem preset_cost (l : Fixed F a₁) (z : Fixed F z₁) (p : Budget T)
    (e : smallBox (a₁ ∘ Y) T) :
    Paid F Y (fun i => preset (a₁ (Y i)) (z₁ (Y i))) T := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  have t := a.fst.seq l
  have d := a.fst.seq z
  have s := rate_cost d a.snd
  have y := (a.snd.eq t.fst.fst.fst.snd).by_test (.int (-1)) s
  have m := l.fst.fst.fst.snd.inc (.num 1)
  have n := l.fst.fst.fst.fst
  have o := Fixed.num (F:=F) (X:=X) 0
  have c := ((Fixed.num 2).pair ((Fixed.bit false).pair (o.pair o))).paid Y p
  have j := l.snd.snd.fst.minimum n (due_cost t d a.snd) Y p e.len
  have k := mapped_cost l.fst.fst z p e
  exact ((m.payTab (.int 0) y Y p (fun i => (e i).1)).pair (n.payTab (.int 0) s Y p e.len)).pair
    (c.pair (((Fixed.int 0).paid Y p).pair (j.pair k)))

end NR53.Alarm.Relay
