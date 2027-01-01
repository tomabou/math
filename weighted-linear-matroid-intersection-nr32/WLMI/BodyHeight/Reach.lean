import WLMI.BodyHeight.Layers

/-!
# Every actual arithmetic leaf has a finite level

A pass using the previous pass as its initial population covers at
least one more instruction. All additive uses, and all successive uses
of an already classified multiplier, fit in a single pass.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

variable {b c k u n r d : ℕ} {w : Fin n → ℚ} {x y : V} {l : List Event} {S T : V → Prop}

theorem pass.input (h : S x) : pass S T l x := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

theorem pass.emission {a : Instruction} (he : (a,x) ∈ l)
    (hx : Args S x) (hc : Controlled S (a,x)) (hy : Inside y (a.apply x)) :
    pass S S l y := by
  induction l with
  | nil => cases he
  | cons e es ih =>
    rw [pass]
    rcases List.mem_cons.mp he with rfl | h
    · exact Or.inr ⟨hx.mono (fun _ h => pass.input h),hc,hy⟩
    · exact Or.inl (ih h)

theorem Level.more (h : Level w u l d x) : Level w u l (d+1) x := by
  rw [Level]
  exact pass.input h

theorem Level.mono (h : Level w u l b x) (hc : b ≤ c) : Level w u l c x := by
  induction hc with
  | refl => exact h
  | step _ ih => exact ih.more

theorem Level.seed (h : Seed w u x) : Level w u l d x :=
  Level.mono (b:=0) h (Nat.zero_le _)

theorem controlled {a : Instruction} (h : Args (Level w u l d) x) :
    Controlled (Level w u l d) (a,x) := by
  cases a <;> simp only [Controlled] <;> try exact trivial
  case rtimes => exact .inl (h.fst.weight (Level.seed .zero))
  case rinv => exact h.weight (Level.seed .zero)
  case nmul => exact .inl (h.fst.natural (Level.seed (.nat _ (Nat.zero_le _))))

theorem Level.step {a : Instruction} (h : Args (Level w u l d) x) (he : (a,x) ∈ l) :
    Args (Level w u l (d+1)) (a.apply x) := by
  have hx := h.mono (fun _ hg => hg.more)
  have hr : ∀ y, Inside y (a.apply x) → Level w u l (d+1) y := by
    intro y hy
    rw [Level]
    exact pass.emission (List.mem_reverse.mpr he) h (controlled h) hy
  cases a <;> simp only [Instruction.apply] at hr ⊢
  case fst => exact hx.fst
  case snd => exact hx.snd
  case some => exact .full hx
  case left => exact .left hx
  case right => exact .right hx
  case read => exact hx.fst.read _
  case emptyList => exact .stack (by simp)
  case pop => exact .pop hx.items
  case push =>
    apply Args.stack
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx.fst
    · exact hx.snd.items _ hy
  case inside => split; exact .full hx; exact .empty
  case separate =>
    split
    · exact .left hx
    · next hi =>
      rw [ite_eq_right hi] at hr
      exact .right (.nat (hr _ (.right .here)))
  all_goals first | exact hx | exact .empty | exact .bit | exact .field |
    exact .nat (hr _ .here) | exact .real (hr _ .here) | exact .int (hr _ .here)

def origin (w : Fin n → ℚ) (u : ℕ) (l : List Event) : History.Policy ℕ where
  Good d := Args (Level w u l d)
  Ext s m t := s ≤ t ∧ t ≤ s+m
  Static i := i ≤ u
  Safe a x := (a,x) ∈ l
  refl _ := ⟨le_rfl,le_rfl⟩
  trans := by intros; omega
  more := by intros; omega
  mono := fun h hx => hx.mono (fun _ hv => hv.mono h.1)
  nat := fun hu hi => .nat (Level.seed (.nat _ (hi.le.trans (hu.trans (le_max_right ..)))))
  prod := Args.prod
  fst := Args.fst
  snd := Args.snd
  inl := Args.out_left
  inr := Args.out_right
  some := Args.maybe
  empty := .empty
  full := Args.full
  items := Args.items
  stack := Args.stack
  array := Args.array
  step := fun {s a x} h he => ⟨s+1,⟨Nat.le_succ _,le_rfl⟩,Level.step h he⟩

theorem tree_static {p : Twin.Tree} (hp : treePeak p ≤ u) :
    History.Static (origin w u l) p := by
  induction p with
  | atom _ => trivial
  | seq _ _ i j | pair _ _ i j =>
    rw [treePeak,max_le_iff] at hp
    exact ⟨i hp.1,j hp.2⟩
  | branch _ _ _ i j f | option _ _ _ i j f | sum _ _ _ i j f | unwind _ _ _ i j f =>
    rw [treePeak,max_le_iff,max_le_iff] at hp
    exact ⟨i hp.1,j hp.2.1,f hp.2.2⟩
  | table _ _ i | alarm _ _ i =>
    rw [treePeak,max_le_iff] at hp
    exact ⟨hp.1,i hp.2⟩
  | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [treePeak,max_le_iff,max_le_iff] at hp
    exact ⟨hp.1,i hp.2.1,j hp.2.2⟩

open Setup

def trace (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n) :=
  (body p (input A B w) ξ).events

def width (p : Compiler) (r n : ℕ) := treePeak (p.run (r,n)).1.2

/-- Each nonfield product or inversion has a multiplier available at
the specified level. No decisions inspect the height of that multiplier. -/
def Classified (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (ξ : Tape p r n) (d : ℕ) : Prop :=
  ∀ e ∈ trace p A B w ξ,
    Controlled (Level w (width p r n) (trace p A B w ξ) d) e

theorem finite_level (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (ξ : Tape p r n) : Classified p A B w ξ (trace p A B w ξ).length := by
  let D := (p.run (r,n)).1.1
  let c := (p.run (r,n)).1.2
  let v : V := .prod (inputValue (input A B w)) (D.load ξ)
  let L := trace p A B w ξ
  let P := origin w (width p r n) L
  have hx : Args (Level w (width p r n) L 0) v := by
    apply Args.prod
    · exact .prod (.array fun _ => .array fun _ => .field)
        (.prod (.array fun _ => .array fun _ => .field) (.array fun i => .real (Level.seed (.weight i))))
    · have tape (E : Draw) (a : E.Space) : Args (Level w (width p r n) L 0) (E.load a) := by
        induction E with
        | empty => exact .unit
        | fair => exact .bit
        | pair _ _ ih ik => exact .prod (ih _) (ik _)
        | array _ _ ih => exact .array fun i => ih (a i)
      exact tape _ ξ
  have hc : History.Static P c := tree_static le_rfl
  have ha : Checked P (observe c v).events := fun _ h => h
  obtain ⟨t,ht,hr,_⟩ := (preserve (s:=0) (x:=v) hc hx).collect ha
  have hn : t ≤ L.length := by
    have hh : t ≤ 0+L.length := ht.2
    omega
  intro e he
  exact controlled ((P.mono (t:=L.length) (n:=L.length) ⟨hn,Nat.le_add_left ..⟩ (hr e he).1))

end WLMI.BodyHeight
