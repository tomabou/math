import NR53.ReelFind
import NR53.PaidWhile

/-! Search stopping at the first success. The two recursive quantities are the charge for the prefix actually read and the resulting answer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}
namespace Seek
variable {D : I → Type} {l : ∀ i, List (D i)}
    {a : I → Z} {f : ∀ i, D i → X}
    {q : ∀ i, D i → Opt Y} {c : ∀ i, D i → ℕ} {x₀ : X} {y₀ : Y}

def charge (c : V → ℕ) (q : V → Opt Y) : List V → ℕ
  | [] => 0
  | u::l => (c u + 1) + if (q u).1 then 0 else charge c q l

def result (y : Y) (q : V → Opt Y) : List V → Opt Y
  | [] => (false,y)
  | u::l => if (q u).1 then q u else result y q l

abbrev Item (l : ∀ i, List (D i)) := Σ i, {u // u ∈ l i}
abbrev State (l : ∀ i, List (D i)) (Y : Type) :=
  Σ i, {u : List (D i) // u ⊆ l i} × Opt Y

def active (j : State l Y) := decide (0 < j.2.1.val.length)
abbrev On (l : ∀ i, List (D i)) (Y : Type) := {j : State l Y // active j = true}

def stack (x : X) (a : I → Z) (f : ∀ i, D i → X) (j : State l Y) :=
  (a j.1,image x (f j.1) j.2.1.val,j.2.2)

def out (x : X) (y : Y) (a : I → Z) (q : ∀ i, D i → Opt Y) (j : State l Y) :=
  (a j.1,nil x,if active j then result y (q j.1) j.2.1.val else j.2.2)

def rate (c : ∀ i, D i → ℕ) (j : State l Y) : ℝ :=
  match j.2.1.val with
  | [] => 1
  | v::_ => (c j.1 v:ℝ) + 1

def cost (c : ∀ i, D i → ℕ) (q : ∀ i, D i → Opt Y) (j : State l Y) : ℝ :=
  (charge (c j.1) (q j.1) j.2.1.val:ℝ) + 1

theorem low : Budget (rate (l := l) (Y := Y) c) := by
  rintro ⟨i,⟨_|⟨v,u⟩,h⟩,y⟩ <;> simp [rate]

theorem enough (j : State l Y) : rate c j ≤ cost c q j := by
  rcases j with ⟨i,⟨_|⟨v,u⟩,h⟩,y⟩ <;> simp [cost,rate,charge]
  exact le_trans (by linarith : (c i v:ℝ) ≤ c i v + 1) (le_add_of_nonneg_right (by split <;> positivity))

theorem nonempty (j : On l Y) : j.val.2.1.val ≠ [] := by
  have h := j.property
  simp [active] at h
  exact List.length_pos_iff.mp h

def first (j : On l Y) : Item l :=
  ⟨j.val.1,⟨_,j.val.2.1.property (List.head_mem (nonempty j))⟩⟩

def action (x : X) (a : I → Z) (f : ∀ i, D i → X)
    (q : ∀ i, D i → Opt Y) (j : On l Y) :=
  let h := q (first j).1 (first j).2.val
  (a j.val.1, if h.1 then nil x else pop x (image x (f j.val.1) j.val.2.1.val),h)

theorem recur (empty : ∀ i v, (q i v).1 = false → q i v = (false,y₀)) (j : On l Y) :
    ∃ i : State l Y, i.2.1.val.length < j.val.2.1.val.length ∧
      out x₀ y₀ a q j.val = out x₀ y₀ a q i ∧ action x₀ a f q j = stack x₀ a f i ∧
      rate c j.val + cost c q i ≤ cost c q j.val := by
  rcases j with ⟨⟨i,⟨_|⟨v,u⟩,h⟩,y⟩,p⟩
  · simp [active] at p
  cases b : (q i v).1 with
  | true =>
    refine ⟨⟨i,⟨[],List.nil_subset _⟩,q i v⟩,?_⟩
    simp [out,stack,action,first,active,cost,rate,charge,result,b]
  | false =>
    refine ⟨⟨i,⟨u,List.subset_of_cons_subset h⟩,(false,y₀)⟩,?_⟩
    have m : q i v = (false,y₀) := empty i v b
    cases u <;> simp [out,stack,action,first,active,cost,rate,charge,result,m]
    linarith

/-! Compiling a variable-cost early return with a length guard. A processed element pays its own test cost, including a constant for the guard and state updates. -/
abbrev Raw (Z X Y : Type) := Z × Data X × Opt Y

theorem step
    (hx : Fixed F (fun _ : X => x₀))
    (body : Paid F (fun j : Item l => (a j.1,f j.1 j.2.val))
      (fun j => q j.1 j.2.val) (fun j => (c j.1 j.2.val:ℝ)+1)) :
    Paid F (fun j : On l Y => stack x₀ a f j.val) (action x₀ a f q)
      (fun j => rate c j.val) := by
  let z := Fixed.var (F := F) (X := Raw Z X Y)
  have h : Budget (fun j : On l Y => rate c j.val) := fun _ => low _
  have inp : Paid F (fun j : On l Y => stack x₀ a f j.val)
      (fun j => (a (first j).1,f (first j).1 (first j).2.val))
      (fun j => rate c j.val) := by
    apply ((z.fst.pair (fixed_head z.snd.fst)).paid _ h).congr
    rintro ⟨⟨i,⟨_|⟨v,u⟩,b⟩,s⟩,p⟩
    · simp [active] at p
    · simp [stack,first]
  have found := inp.seq ((body.pull first).mono (by
    rintro ⟨⟨i,⟨_|⟨v,u⟩,b⟩,s⟩,p⟩
    · simp [active] at p
    · exact le_rfl))
  let v := Fixed.var (F := F) (X := Raw Z X Y × Opt Y)
  let d := (fixed_head v.fst.snd.fst).seq hx
  exact (Paid.input.pair found).thenFixed (v.fst.fst.pair
    ((v.snd.fst.branch (fixed_nil d) (fixed_pop d v.fst.snd.fst)).pair v.snd)) h

theorem program
    (hx : Fixed F (fun _ : X => x₀))
    (empty : ∀ i v, (q i v).1 = false → q i v = (false,y₀))
    (body : Paid F (fun j : Item l => (a j.1,f j.1 j.2.val))
      (fun j => q j.1 j.2.val) (fun j => (c j.1 j.2.val:ℝ)+1)) :
    Paid F (stack (l := l) (Y := Y) x₀ a f) (out x₀ y₀ a q) (cost c q) := by
  apply Paid.runWhile (g := active) (n := fun j => j.2.1.val.length)
    (fun j => j.2.1.val.length) (fun _ => le_rfl) low enough _
    Paid.input.snd.fst.fst _ (action x₀ a f q) (recur empty) (step hx body)
  · rintro ⟨i,⟨_|⟨v,u⟩,b⟩,s⟩ <;> simp [active,stack,out]
  · let z := Fixed.var (F := F) (X := Raw Z X Y)
    exact ((Fixed.num 0).lt z.snd.fst.fst).paid _ low

theorem paid
    (hx : Fixed F (fun _ : X => x₀)) (hy : Fixed F (fun _ : Z => y₀))
    (empty : ∀ i v, (q i v).1 = false → q i v = (false,y₀))
    (body : Paid F (fun j : Item l => (a j.1,f j.1 j.2.val))
      (fun j => q j.1 j.2.val) (fun j => (c j.1 j.2.val:ℝ)+1)) :
    Paid F (fun i => (a i,image x₀ (f i) (l i))) (fun i => result y₀ (q i) (l i))
      (fun i => (charge (c i) (q i) (l i):ℝ)+1) := by
  let enter := fun i => (⟨i,⟨l i,fun _ h => h⟩,false,y₀⟩ : State l Y)
  have start := ((Fixed.bit false).pair (Fixed.var.fst.seq hy)).paid
    (fun i => (a i,image x₀ (f i) (l i))) (fun i => (low _).trans (enough (q := q) (c := c) (enter i)))
  apply ((Paid.input.fst.pair (Paid.input.snd.pair start)).seq
    ((program hx empty body).pull enter)).snd.snd.congr
  intro i
  simp only [enter,out,active]
  have b (u : List (D i)) :
      (if decide (0 < u.length) then result y₀ (q i) u else (false,y₀)) = result y₀ (q i) u := by
    cases u <;> simp [result]
  exact b _

end Seek

end NR53.Reel
