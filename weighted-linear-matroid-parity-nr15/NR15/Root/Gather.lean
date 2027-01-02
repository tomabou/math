import NR15.Root.Frontier

/-! Both initial and successive breadth-first layers share one program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {w : Wave}

abbrev Job (F : Type) := (Stencil F × Stack) × Mem Bool × Bool
abbrev Result := Mem Bool × Spool × Stack
def brush (x : Job F) := Stack.spread x.1.2 x.2.1 (fun _ => x.2.2)
def tape (x : Job F) := (x.1.2,list x.1.1)
def Gather : Row (Job F) Result := fun x y t =>
  1 ≤ t ∧ (x.1.2.1:ℝ) ≤ t ∧ y.1 = brush x ∧
    (∃ c, Spool.Form (tape x) y.2.1 c ∧ c ≤ t) ∧
    SetBox.Compute (y.1,x.2.2,y.2.1) y.2.2 t

theorem pay_gather : Bill F (Gather (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have u : Budget T := fun i => (h i).1
  have q := Stack.pay_spread (F:=F) (g:=fun z : Job F × ℕ => z.1.2.2) (by circuit)
    (l:=fun z => z.1.2) (by circuit) (b:=fun z => z.2.1) (by circuit)
    u (a:=a) (fun i => (h i).2.1)
  have w : Paid F a (fun i => (b i).1) T := q.congr fun i => (h i).2.2.1.symm
  choose c v p using fun i => (h i).2.2.2.1
  have l := ((show Fixed F (tape (F:=F)) by circuit).paid a u).seq
    ((Spool.pay.paid (b:=fun i => (b i).2.1) v).mono p)
  have t := (w.pair (Paid.input.snd.snd.pair l)).seq
    (SetBox.pay.paid (b:=fun i => (b i).2.2) fun i => (h i).2.2.2.2)
  exact w.pair (l.pair t)

def seedJob (x : Stencil F) (u : Stack) : Job F := ((x,u),fun _ => false,true)
def advanceJob (x : Stencil F) (w : Wave) : Job F := ((x,w.2.2),w.1,false)
def beginWave (x : Stencil F) (u : Stack) := seed x u (brush (seedJob x u))
def advanceStep (w : Wave) (v : Result) : Layer × Wave :=
  (((w.1,v.1),w.2.2,v.2.1),v.1,w.2.1-w.2.2.1,v.2.2)

theorem Valid.gather (p : Valid K L δ e χ x μ A) (g : Stack.Lists u (A.image e))
    (m : Mem Bool) (f : Bool) :
    let j : Job F := ((x,u),m,f)
    let z := Spool.form u (list x)
    Gather j (brush j,z,SetBox.result (brush j) f z) (rate (cap x) (units x μ e A)) := by
  obtain ⟨b,_⟩ := Spool.form_correct (p:=list x) (E:=edges K δ) g p.numbered (fun _ h => p.names h)
  have q : u.1 + (Spool.form u (list x)).1 ≤ units x μ e A := by
    rw [b,g.2,card_image_of_injective _ p.numbered]
    simpa [sum_add_distrib,units] using sum_le_sum (s:=A) (fun _ h => p.length h)
  have y : 1+(u.1:ℝ)+(Spool.form u (list x)).1 ≤ rate (cap x) (units x μ e A) := by
    rw [add_assoc]
    exact (add_le_add le_rfl (show (u.1:ℝ)+_ ≤ _ by exact_mod_cast q)).trans (rate_ge ..)
  let z := Spool.form u (list x)
  have h : 1+(u.1:ℝ)+z.1 ≤ rate (cap x) (units x μ e A) := y
  exact ⟨rate_pos ..,(show (u.1:ℝ) ≤ _ from by linarith),rfl,⟨_,Spool.run ..,y⟩,
    rate_pos ..,(show (z.1:ℝ) ≤ _ from by linarith),rfl⟩

theorem Valid.first (p : Valid K L δ e χ x μ A) (g : Stack.Lists u (A.image e)) :
    Live e (edges K δ) A (beginWave x u) := by
  apply p.seed g
  intro i
  have h : e i ∈ support u ↔ i ∈ A := by simp [g.1,p.numbered.eq_iff]
  rw [← h]
  dsimp only [brush,seedJob]
  by_cases c : e i ∈ support u
  · rw [Stack.spread_on c]; exact iff_of_true rfl c
  rw [Stack.spread_off c]
  exact iff_of_false Bool.false_ne_true c

def Down : Row (Stencil F × Wave) (Layer × Wave) := fun z y t =>
  1 ≤ t ∧ ∃ v, Gather (advanceJob z.1 z.2) v t ∧ y = advanceStep z.2 v

theorem pay_down : Bill F (Down (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have y : Budget T := fun i => (h i).1
  choose v p q using fun i => (h i).2
  have z := ((show Fixed F (fun z : Stencil F × Wave => advanceJob z.1 z.2) by circuit).paid a y).seq
    (pay_gather.paid p)
  exact ((Paid.input.snd.pair z).thenFixed
    (show Fixed F (fun z : Wave × Result => advanceStep z.1 z.2) by circuit) y).congr
      fun i => (q i).symm

theorem Valid.down (p : Valid K L δ e χ x μ A) (h : Live e (edges K δ) A w) :
    Down (x,w) (Layers.save x w,Layers.advance x w) (rate (cap x) (units x μ e (rim (edges K δ) A))) :=
  ⟨rate_pos ..,_,(p.sub (rim_sub _ _)).gather h.front _ false,rfl⟩

end NR15.Root.DNS.Layers
