import NR15.Flag.Pfaffian

/-!
Side-star elimination. A choice omits a star or uses its hub with
one of its arms. Summing all weighted choices before taking a two-
or four-entry response leaves an ordinary Pfaffian when every
nonempty choice on its own has zero response.
-/
set_option autoImplicit false
namespace NR15.Flag.Pf
open Finset

variable {K I : Type*} [CommRing K]

theorem c_mix (s : Finset I) (w : I → K) (A : I → I → K) (f : Form I K) (l : List I) :
    c (fun j => ∑ a ∈ s, w a*A a j) f l = ∑ a ∈ s, w a * c (A a) f l := by
  induction l generalizing f with
  | nil => simp [c]
  | cons i l ih =>
    rw [c,ih,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [c]; ring

structure Star (I K : Type*) where
  hub : I
  arms : Finset I
  wt : I → K

def Star.add (s : Star I K) (f : Form I K) : Form I K :=
  fun l => f l + ∑ a ∈ s.arms, s.wt a * f (s.hub::a::l)

def Star.update (s : Star I K) (A : I → I → K) :=
  adjust A (fun j => ∑ a ∈ s.arms, s.wt a*A a j) (A s.hub)

theorem Represents.add {A : I → I → K} {f : Form I K} (h : Represents A f)
    (s : Star I K) (van : ∀ a ∈ s.arms, f [s.hub,a] = 0) :
    Represents (s.update A) (s.add f) := by
  have eq : s.add f = alter (fun j => ∑ a ∈ s.arms, s.wt a*A a j) (A s.hub) f := by
    funext l
    unfold Star.add alter
    rw [c_mix]
    refine congrArg (f l + ·) (sum_congr rfl fun a ha => ?_)
    rw [h.prepend,← h.pair,van a ha,zero_mul,zero_sub,anti (A s.hub),neg_neg]
  rw [eq]
  exact h.adjust _ _

def Skew (A : I → I → K) := ∀ i j, A i j = -A j i

theorem Skew.update {A : I → I → K} (h : Skew A) (s : Star I K) : Skew (s.update A) := by
  intro i j
  unfold Star.update adjust
  rw [h i j]
  ring

inductive Choices : List (Star I K) → List I → Prop where
  | empty : Choices [] []
  | omitStar {ss l} (s : Star I K) (h : Choices ss l) : Choices (s::ss) l
  | take {ss l} (s : Star I K) {a} (ha : a ∈ s.arms) (h : Choices ss l) :
      Choices (s::ss) (s.hub::a::l)

omit [CommRing K] in
theorem Choices.nil (ss : List (Star I K)) : Choices ss [] := by
  induction ss with
  | nil => exact .empty
  | cons s ss h => exact .omitStar s h

/-- Vanishing of nonempty principal Pfaffians of legal side choices.
An optional fixed pair at the end is included in the same predicate. -/
def Dead (f : Form I K) (ss : List (Star I K)) (tail : List I) :=
  ∀ l, Choices ss l → l ++ tail ≠ [] → f (l ++ tail) = 0

variable {A : I → I → K} {f : Form I K} {s : Star I K} {ss : List (Star I K)} {t : List I}

theorem Dead.first (h : Dead f (s::ss) []) : ∀ a ∈ s.arms, f [s.hub,a] = 0 :=
  fun a ha => h _ (.take s ha (.nil ss)) (by simp)

theorem Dead.step (h : Dead f (s::ss) t) : Dead (s.add f) ss t := by
  intro l v ne
  unfold Star.add
  rw [h _ (.omitStar s v) ne,zero_add]
  exact sum_eq_zero fun a ha => by
    have m := h _ (.take s ha v) (by simp)
    rw [List.cons_append,List.cons_append] at m
    rw [m,mul_zero]

def process (f : Form I K) : List (Star I K) → Form I K
  | [] => f
  | s::ss => process (s.add f) ss

def matrix (A : I → I → K) : List (Star I K) → I → I → K
  | [] => A
  | s::ss => matrix (s.update A) ss

theorem Dead.result (h : Dead f ss t) (ne : t ≠ []) : process f ss t = 0 := by
  induction ss generalizing f with
  | nil => exact h [] .empty ne
  | cons s ss ih => exact ih h.step

theorem Represents.process (h : Represents A f) (d : Dead f ss []) :
    Represents (matrix A ss) (Pf.process f ss) := by
  induction ss generalizing A f with
  | nil => exact h
  | cons s ss ih => exact ih (h.add s d.first) d.step

theorem Skew.matrix (h : Skew A) (ss : List (Star I K)) : Skew (Pf.matrix A ss) := by
  induction ss generalizing A with
  | nil => exact h
  | cons s ss ih => exact ih (h.update s)

abbrev bracket (A : I → I → K) (ss : List (Star I K)) := process (pf A) ss

/-- FV1, with direct side choices and no auxiliary variables for the
empty choice. The signs are uniform in every characteristic. -/
theorem four (h : Skew A) (d : Dead (pf A) ss []) (x y z w : I)
    (p : Dead (pf A) ss [y,w]) :
    bracket A ss [x,y,z,w] =
      bracket A ss [x,y] * bracket A ss [z,w] -
      bracket A ss [x,w] * bracket A ss [z,y] := by
  have t := (pf_ok A).process d
  have u := p.result (by simp)
  rw [t.pair] at u
  unfold bracket
  rw [t.four,t.pair,t.pair,t.pair,t.pair,u,h.matrix ss y z]
  ring

end NR15.Flag.Pf
