import NR15.Root.RouteFold

/-! The search starts at a list meeting all targets. A target
can leave this list only while it contains the active component.
No adjacency lists need to be scanned merely to start a search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m : ℕ} {r : Mem ℕ}
  {s : Trail} {x : Desk} {z : Stack}

def Meets (e : I → ℕ) (z : Stack) (S : Finset I) :=
  ∃ j < z.1, ∃ i ∈ S, e i = z.2 j

theorem Stack.Names.meets (h : Stack.Names e z T) (m : i ∈ T) (d : i ∈ S) :
    Meets e z S := by
  have u : e i ∈ (range z.1).image z.2 := by rw [h]; exact mem_image_of_mem _ m
  obtain ⟨j,v,b⟩ := mem_image.mp u
  exact ⟨j,mem_range.mp v,_,d,b.symm⟩

abbrev World := Desk × Trail × Stack × ℕ

namespace World
variable {w : World}

def front (w : World) := w.2.1.1.top
def cell (w : World) := w.1.2 (front w)
def level (w : World) := w.2.1.1.1
def todo (w : World) := w.2.2.1
def goal (w : World) := w.2.2.2

structure Valid (t : Trial K L) (a : I → Finset I) (e : I → ℕ) (w : World)
    (r : Mem ℕ) : Prop where
  desk : Desk.Valid t a e w.1 r
  trail : Clean e r w.2.1
  route : Route t e r w.2.1
  pending : Pending t e r w.2.1 (goal w)
  intact : Intact w.1 w.2.1
  legal : ∀ j < (todo w).1, (todo w).2 j ∈ names e
  seek : ∀ S, t.target S → Meets e (todo w) S ∨ 0 < level w ∧ Takes e r w.2.1 S

def init (x : Desk) (z : Stack) : World := (x,fresh,z,0)

theorem initial (v : Desk.Valid t a e x r) (h : Stack.Names e z T)
    (f : ∀ S, t.target S → ∃ i ∈ T, i ∈ S) : Valid t a e (init x z) r := by
  refine ⟨v,Trail.initial _ _,initial_route _ _ _,inactive _ _ _ _,Intact.zero _,?_,?_⟩
  · intro j m
    change z.2 j ∈ names e
    have u := mem_image_of_mem z.2 (mem_range.mpr (show j < z.1 from m))
    rw [h] at u
    obtain ⟨i,_,y⟩ := mem_image.mp u
    exact y ▸ named e i
  intro S g
  obtain ⟨i,p,q⟩ := f _ g
  exact Or.inl (h.meets p q)

theorem Valid.here (v : Valid t a e w r) (n : 0 < level w) :
    Cell.Good t a e (fib e r (front w)) (cell w) := v.desk.data _ (v.trail.top n)

theorem Valid.seed (v : Valid t a e w r) (k : 0 < (todo w).1) :
    (todo w).top ∈ names e := v.legal _ (by omega : (todo w).1-1 < (todo w).1)

def launch (w : World) (k : ℕ) : World := (w.1,w.2.1.up k,(todo w).pop,0)

theorem Valid.launch (v : Valid t a e w r) (n : level w = 0) (m : 0 < (todo w).1)
    (g : k = r (todo w).top) : Valid t a e (World.launch w k) r := by
  have b := v.seed m
  have u : root e r k := g.symm ▸ (show root e r (r (todo w).top) from
    ⟨v.desk.forest.root _ b,v.desk.forest.fixed _ b⟩)
  have p : w.2.1.2 k = 0 := by
    by_contra e
    have l := (v.trail.stored _ e).1
    unfold level at n
    omega
  have z : ¬0 < w.2.1.1.1 := by unfold level at n; omega
  refine ⟨v.desk,v.trail.up u p,v.route.up (fun d => (z d).elim),inactive _ _ _ _,
    v.intact.up (fun d => (z d).elim) _,fun _ j => v.legal _ (lt_of_lt_of_le j
      (Nat.sub_le _ 1)),?_⟩
  intro S t₁
  obtain ⟨j,a,i,c,d⟩ | ⟨y,_⟩ := v.seek S t₁
  · rcases lt_or_eq_of_le (by omega : j ≤ (todo w).1-1) with h|h
    · exact Or.inl ⟨j,h,_,c,d⟩
    right
    refine ⟨Nat.succ_pos _,?_⟩
    change Takes e r (w.2.1.up k) S
    unfold Takes
    rw [up_top]
    have q : i ∈ fib e r k := mem_fib.mpr (by rw [d,h,g]; rfl)
    exact (v.desk.data k u).tied _ t₁ _ q c
  omega

def retire (w : World) : World := (w.1,w.2.1.down,todo w,0)

theorem Valid.retire (v : Valid t a e w r) (n : 0 < level w)
    (g : (cell w).1 = false) : Valid t a e (World.retire w) r := by
  refine ⟨v.desk,v.trail.down,v.route.down,inactive _ _ _ _,v.intact.down,v.legal,?_⟩
  intro S h
  rcases v.seek S h with j|⟨_,u⟩
  · exact Or.inl j
  exact ((v.here n).none g h u).elim

end World
end NR15.Root.DNS
