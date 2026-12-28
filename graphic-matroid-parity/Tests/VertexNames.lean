import Tests.RenameChecks

/-!
# Permuting vertex names leaves the event sequence of every test unchanged

These statements allow any permutation, any fixed cutoff and independent
continuations. They preserve the order of the two endpoints on each edge.
The guards include a rejection by all tests and a contrast between
an event class and the value of a flag.
-/

namespace GMP.Screen.Names

open GMP.Execution GMP.Reduction.ArrayCode

variable {n m : ℕ} {X Y : Type} {e : Equiv.Perm (Fin n)}
  {a b : Array ℕ} {d f : Cells}

variable {G H : Instance (Fin n) (Fin m)}

theorem Renaming.stages (g : Renaming e G H) (L : ℕ) :
    ∀ f ∈ Shortcut.tests L, SameCheck f (GMP.encode G) (GMP.encode H) := by
  intro f mem
  simp only [Shortcut.tests,Shortcut.stages,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact g.first
  · exact g.span false
  · exact g.span true
  exact g.front L

open GMP.Shortcut

def SameReadout (fs : List Check) (x y : GMP.Input) : Prop :=
  (inspect fs x).parts = (inspect fs y).parts ∧
    ((∃ a, (inspect fs x).answer = .inl a ∧ (inspect fs y).answer = .inl a) ∨
      ((inspect fs x).answer = .inr x ∧ (inspect fs y).answer = .inr y))

theorem sameReadout {fs : List Check} {x y : GMP.Input} (h : ∀ f ∈ fs, SameCheck f x y) :
    SameReadout fs x y := by
  induction fs with
  | nil => exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  | cons f fs ih =>
    obtain ⟨a,b,E,A,B⟩ := h f List.mem_cons_self
    obtain ⟨eq,ans⟩ := ih (fun t ht => h t (List.mem_cons_of_mem f ht))
    cases b
    · simp only [SameReadout,inspect,A,B,Bool.false_eq_true,ite_false,eq]
      exact ⟨trivial,ans⟩
    simp only [SameReadout,inspect,A,B,ite_true]
    exact ⟨trivial,.inl ⟨a,rfl,rfl⟩⟩

/-- Equal event tags, in order, including each dispatch. When the tests
    decline, the attached continuations get their own original inputs.
    No invariance of either continuation is assumed. -/
theorem Renaming.trace (g : Renaming e G H) (L : ℕ) :
    let fs := tests L
    let x := GMP.encode G
    let y := GMP.encode H
    (inspect fs x).parts = (inspect fs y).parts ∧
      ((∃ a, (inspect fs x).answer = .inl a ∧ (inspect fs y).answer = .inl a ∧
        ∀ p q : GraphicCode, (Shortcut.compile fs p).eval x = (Shortcut.compile fs q).eval y) ∨
       ((inspect fs x).answer = .inr x ∧ (inspect fs y).answer = .inr y ∧
        ∀ p q : GraphicCode, (Shortcut.compile fs p).eval x = (Shortcut.compile fs q).eval y ↔
          p.eval x = q.eval y)) := by
  obtain ⟨eq,ans⟩ := sameReadout (g.stages L)
  refine ⟨eq,?_⟩
  rcases ans with ⟨a,h,k⟩|⟨h,k⟩
  · refine .inl ⟨a,h,k,?_⟩
    intro p q
    rw [(Code.executes_iff ..).mp (inspect_hit h p),(Code.executes_iff ..).mp (inspect_hit k q),eq]
  refine .inr ⟨h,k,?_⟩
  intro p q
  rw [(Code.executes_iff ..).mp (inspect_miss h p),(Code.executes_iff ..).mp (inspect_miss k q),eq]
  simp [Prod.ext_iff]

end GMP.Screen.Names

namespace VertexNames

open GMP GMP.Execution GMP.Shortcut

/- Same labels and endpoint order as Tests/Nineteen.lean, with the
replacement at position 48, plus 40 pairs of spokes and the two bridge pairs. -/
def raw : Array ℕ := #[0,1,0,2, 0,3,0,4, 0,7,0,6,
  0,9,0,10, 0,11,0,12, 0,13,0,14,
  6,5,1,9, 6,5,0,2, 0,5,0,3,
  0,4,0,1, 5,8,0,7, 0,10,0,11,
  3,12,0,13, 15,16,0,14, 17,18,0,9] ++
  (Array.ofFn fun k : Fin 160 => if k.val % 2 = 0 then 0 else 19 + k.val / 2) ++
  #[0,15,19,21, 0,17,23,25]

def rho (i : ℕ) : ℕ :=
  if i = 0 then 92 else if i < 5 then i-1 else if i = 5 then 93 else
  if i < 8 then i-2 else if i = 8 then 94 else if i < 15 then i-3 else
  if i < 19 then i+80 else i-7

def unname (i : ℕ) : ℕ :=
  if i < 4 then i+1 else if i < 6 then i+2 else if i < 12 then i+3 else
  if i < 92 then i+7 else if i = 92 then 0 else if i = 93 then 5 else
  if i = 94 then 8 else i-80

theorem permutation : Function.Bijective (fun i : Fin 99 =>
    (⟨rho i.val,by unfold rho; split_ifs <;> omega⟩ : Fin 99)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  have inv : ∀ i : Fin 99, unname (rho i.val) = i.val := by decide
  intro i j h
  have eq : rho i.val = rho j.val := congrArg Fin.val h
  exact Fin.ext ((inv i).symm.trans ((congrArg unname eq).trans (inv j)))

def x : GMP.Input := (99,raw)
def y : GMP.Input := (99,raw.map rho)

/-- A stage returns its own input on either side, the same candidate mask
and a negative decision. Compare the ordered event tags before dispatch. -/
def stage (f : Check) (count : ℕ) : Bool :=
  let a := f.eval x
  let b := f.eval y
  a.1.1.1 == x && b.1.1.1 == y && a.1.1.2 == b.1.1.2 &&
    a.1.1.2.toList.count true == count && !a.1.2 && !b.1.2 && a.2 == b.2

#guard (tests 8).length == 4 && ((tests 8).zipWith stage [48,48,46,0]).all id

/-- Include each final assignment and guard. The answers on rejection
retain the unequal arrays, even though the four traces agree. -/
def rejected : Bool :=
  let a := inspect (tests 8) x
  let b := inspect (tests 8) y
  match a.answer,b.answer with
  | .inr u,.inr v =>
    u == x && v == y && x != y && a.parts == b.parts &&
    a.parts.map List.length == [8994,14121,13614,180]
  | _,_ => false

#guard rejected

/-- Equal sequences of event classes do not by themselves determine a
    decision. Two inputs unrelated by a vertex permutation share the
    first 364 events but the second dispatch takes different arms. -/
def differentFlags : Bool :=
  let u : GMP.Input := (3,#[0,0,1,1])
  let v : GMP.Input := (3,#[0,0,1,2])
  let a := inspect (tests 8) u
  let b := inspect (tests 8) v
  let c := inspect (tests 0) v
  match a.answer,b.answer,c.answer with
  | .inl l,.inl r,.inr w =>
    l == #[false] && r == l && w == v &&
    a.parts == b.parts.take 2 && a.parts == c.parts.take 2 &&
    a.parts.map List.length == [157,207] &&
    b.parts.map List.length == [157,207,203,228] &&
    c.parts.map List.length == [157,207,203,12]
  | _,_,_ => false

#guard differentFlags

end VertexNames

