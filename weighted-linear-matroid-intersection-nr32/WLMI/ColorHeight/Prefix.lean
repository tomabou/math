import WLMI.ColorHeight.Plain
import WLMI.ColorHeight.Trace
import WLMI.ColorHeight.Rules

/-! # A bound from the number of instructions already observed -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin BodyHeight WeightBits Journal
variable {N d b k n m : ℕ} {x : V} {c p q : Twin.Tree} {o : Instruction}
  {s t : List Event}

theorem height_mono {r : ℝ} (h : RealHeight r b) (hb : b ≤ k) : RealHeight r k := by
  obtain ⟨z,e,hz⟩ := h
  exact ⟨z,e,hz.mono hb⟩

theorem guard_mono (h : RealGuard b o x) (hb : b ≤ k) : RealGuard k o x := by
  intro hn
  have g := h hn
  cases o <;> try exact trivial
  case nmul => exact False.elim (hn rfl)
  case rtimes => exact Or.imp (fun z => height_mono z hb) (fun z => height_mono z hb) g
  case rinv => exact height_mono g hb

def Timely (n : ℕ) (s : List Event) : Prop :=
  ∀ a e b, s = a ++ e :: b → RealGuard (budget (n+a.length)) e.1 e.2

theorem Timely.mono (h : Timely n s) (hn : n ≤ m) : Timely m s := by
  intro a e b eq
  exact guard_mono (h _ _ _ eq) (by unfold budget; omega)

theorem Timely.join (h : Timely n s) (g : Timely (n+s.length) t) :
    Timely n (s ++ t) := by
  intro a e b eq
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,hl⟩|⟨l,ha,hl⟩
  · rw [List.length_append,←Nat.add_assoc]
    exact g _ _ _ hl
  · cases l with
    | nil =>
      rw [List.append_nil] at ha
      rw [←ha]
      exact g [] e b hl.symm
    | cons u l =>
      rw [List.cons_append,List.cons.injEq] at hl
      rw [←hl.1] at ha
      exact h _ _ _ ha

theorem Timely.append (h : Timely n s) (g : Timely n t) : Timely n (s ++ t) :=
  h.join (g.mono (Nat.le_add_right ..))

theorem Timely.cut (h : Timely n (s ++ t)) : Timely n s := by
  intro a e b eq
  rw [eq] at h
  exact h a e (b ++ t) (by rw [List.append_assoc,List.cons_append])

theorem Timely.seen (h : Timely n s) (e : Event) (he : e ∈ s) :
    RealGuard (budget (n+s.length)) e.1 e.2 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem he
  exact guard_mono (h a _ b rfl) (by unfold budget; rw [List.length_append]; omega)

theorem Safe.timely (h : Safe (budget N) c) (x : V) : Timely N (ev c x) :=
  fun a e b eq => guard_mono (h x e (by change e ∈ ev _ _; rw [eq]; simp))
    (by unfold budget; omega)

def Clocked (c : Twin.Tree) := ∀ x, Timely 0 (ev c x)

theorem Clocked.simple (h : plainTree c = true) : Clocked c :=
  fun x => (Safe.simple h).timely x

theorem Clocked.seq (h : Clocked p) (g : Clocked q) : Clocked (.seq p q) := by
  intro x
  rw [ev_seq]
  exact (h x).append (g _)

theorem Clocked.pair (h : Clocked p) (g : Clocked q) : Clocked (.pair p q) := by
  intro x
  rw [ev_pair]
  exact (h x).append (g _)

theorem Clocked.paid (h : Clocked p) (hn : ∀ x, N ≤ (ev p x).length)
    (g : Safe (budget N) q) : Clocked (.seq p q) := by
  intro x
  rw [ev_seq]
  exact (h x).join ((g.timely _).mono (by simpa using hn x))

theorem Clocked.alarm (h : Clocked c) (k : ℕ) : Clocked (.alarm k c) := by
  intro x
  unfold ev
  rw [observe,ev_delay,events_bind,Journal.events,List.append_nil]
  obtain ⟨r,hr⟩ := watched (observe c x) k
  exact Timely.cut (t:=r) (by rw [←hr]; exact h x)

theorem fill_length {f : Fin n → Journal V} (h : ∀ i, 1 ≤ (f i).events.length) :
    n ≤ (fill n f).events.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [fill,ev_delay,events_bind,events_bind,Journal.events,List.append_nil,List.length_append]
    conv_lhs => rw [Nat.add_comm n]
    exact Nat.add_le_add (h _) (ih (fun i => h i.succ))

theorem table_length (p : Twin.Tree) (h : ∀ x, 1 ≤ (ev p x).length) (n : ℕ) (x : V) :
    n ≤ (ev (.table n p) x).length := by
  unfold ev
  rw [observe,events_bind,Journal.events,List.append_nil]
  exact fill_length (fun _ => h _)

end WLMI.ColorHeight
