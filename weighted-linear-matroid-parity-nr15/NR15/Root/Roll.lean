import NR15.Root.Gather

/-! Verdict representation and explicit stack for breadth-first layers. -/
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

abbrev Pick := Bool × Mem Bool × Forest.Data × ℕ
def none : Pick := (false,(fun _ => false),Forest.zero,0)
def direct (m : Mem Bool) : Pick := (true,m,Forest.zero,0)
def component (w : World) : Pick :=
  (true,(fun _ => false),w.1.1,World.front w+1)
def selected (z : Pick) (j k : ℕ) :=
  if z.2.2.2 = 0 then z.2.1 j else decide (k+1 = z.2.2.2)
def hit (z : Pick) (r : Mem ℕ) (j : ℕ) := selected z j (r j)
def Found (L : I → H) (K : Matrix I I F) (e : I → ℕ) (z : Pick) :=
  z.1 = true ∧ ∃ S, Proper L K S ∧ ∃ r,
    Forest.Good (DNS.names e) z.2.2.1 r ∧ Flag e S (hit z r)

theorem Found.direct (h : Proper L K S) (p : Flag e S m) : Found L K e (direct m) :=
  ⟨rfl,S,h,id,Forest.initial _,p⟩

theorem Found.component {w : World} (p : Proper L K (fib e r (World.front w)))
    (g : Forest.Good (DNS.names e) w.1.1 r) : Found L K e (component w) := by
  refine ⟨rfl,_,p,r,g,?_⟩
  intro i
  simp [hit,selected,Layers.component]

abbrev StackTrace := ℕ × Mem Layer
def emptyLayer : Layer := (((fun _ => false),fun _ => false),Stack.zero,Spool.zero)
def blank : StackTrace := (0,fun _ => emptyLayer)
def push (s : StackTrace) (l : Layer) : StackTrace := (s.1+1,store s.2 s.1 l)
def pop (s : StackTrace) : StackTrace := (s.1-1,s.2)
def top (s : StackTrace) := s.2 (s.1-1)
def Matches (s t : StackTrace) := t.1 = s.1 ∧ ∀ i < s.1, t.2 i = s.2 i

theorem Matches.self (s : StackTrace) : Matches s s := ⟨rfl,fun _ _ => rfl⟩
theorem Matches.prev {s t : StackTrace} {l : Layer} (h : Matches (push s l) t) :
    0 < t.1 ∧ top t = l ∧ Matches s (pop t) := by
  have a : t.1 = s.1+1 := h.1
  refine ⟨by omega,?_,by simp [pop,a],?_⟩
  · rw [top,a,Nat.add_sub_cancel,h.2 _ (Nat.lt_succ_self _)]; exact store_same .. 
  intro i e
  rw [pop]
  exact (h.2 _ (e.trans (Nat.lt_succ_self _))).trans (store_other _ _ e.ne)

abbrev Context (F : Type) := Stencil F × ℕ
abbrev State (F : Type) := (Context F × Bool) × StackTrace × Wave × Desk × Pick
def dark : Desk := (Forest.zero,fun _ => (false,0,Stack.zero))
def emptyWave : Wave := ((fun _ => false),0,Stack.zero)

def call (c : Context F) (s : StackTrace) (w : Wave) : State F :=
  ((c,true),s,w,dark,none)
def resume (c : Context F) (s : StackTrace) (y : Desk) : State F :=
  ((c,false),s,emptyWave,y,none)
def finishWith (c : Context F) (p : Pick) : State F :=
  ((c,false),blank,emptyWave,dark,p)
def result (z : State F) := z.2.2.2.2
def active (z : State F) := z.1.2 || decide (0 < z.2.1.1)

def Returned (K : Matrix I I F) (L : I → H) (δ : I → Finset I) (e : I → ℕ)
    (c : Context F) (s : StackTrace) (A : Finset I) (z : State F) :=
  (active z = false ∧ Found L K e (result z)) ∨
  ((∀ S ⊆ A, ¬Proper L K S) ∧ ∃ t y r, Matches s t ∧ z = resume c t y ∧
    Base e (edges K δ) A y r)

end NR15.Root.DNS.Layers
