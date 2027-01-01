import FastLDMI.Heron.Buckets

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


def dropAt (l : List U) {m : ℕ} (T : Fin m → Option U)
    (n : ℕ) (P : List (V l)) : Pulse (List (V l)) := do
  let y ← restrict m n
  Pulse.cases y (fun _ => ref P) (fun j => do
    let i ← Pulse.read T j
    Pulse.cases i (fun _ => ref P) (fun x => Pulse.cons (inl x) P))

def descending (l : List U) {m : ℕ} (T : Fin m → Option U) : ℕ → Pulse (List (V l))
  | 0 => do let _ ← ref false; ref []
  | n+1 => do
    let _ ← minus (n+1) 1
    let a ← descending l T n
    dropAt l T n a

theorem charge (l : List U) {m : ℕ} (T : Fin m → Option U) (n : ℕ) (z : n ≤ m) :
    (descending l T n).time ≤ 3+30*n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have u : n < m := z
    have a := ih (le_of_lt u)
    rw [descending]
    simp only [bind_time,minus,dropAt,restrict_time,restrict_val,dif_pos u,Pulse.cases,
      Pulse.read]
    cases T ⟨n,u⟩ <;> simp [ref_time,Pulse.cons] <;> omega

def order (w₀ : Axis U) (l : List U) (S : Slots U) (h : U) := do
  let T ← buckets w₀ S h
  descending l T w₀.len

theorem order_time (w₀ : Axis U) (l : List U) (S : Slots U) (h : U) :
    (order w₀ l S h).time ≤ 12+94*w₀.len := by
  rw [order,bind_time]
  have := charge l (buckets w₀ S h).val w₀.len le_rfl
  have := buckets_time w₀ S h
  omega

include w

theorem part (w₀ : Axis U) (l : List U) (n : ℕ) (z : n ≤ w₀.len) :
    let P := (descending l (buckets w₀ S h).val n).val
    (∀ b, b ∈ P ↔ ∃ i, b = inl i ∧ S.hub i = h ∧ i ≠ h ∧ S.height i < n) ∧
    P.Pairwise (fun i j => S.height (proj l j) < S.height (proj l i)) := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    obtain ⟨e,p⟩ := ih (Nat.le_of_lt z)
    have k : n < w₀.len := z
    let v : Fin w₀.len := ⟨n,k⟩
    have q (i : U) : (buckets w₀ S h).val v = some i ↔
        S.hub i = h ∧ i ≠ h ∧ S.height i = n := bucket_iff (w:=w) v
    rw [descending]
    simp only [bind_val,dropAt,restrict_val,dif_pos k,Pulse.cases,Pulse.read]
    generalize hz : (buckets w₀ S h).val ⟨n,k⟩ = y
    rcases y with _|i
    · refine ⟨fun b => ?_,p⟩
      change b ∈ (descending l (buckets w₀ S h).val n).val ↔ _
      rw [e]
      constructor
      · rintro ⟨j,u,a,r,t⟩;exact ⟨j,u,a,r,by omega⟩
      rintro ⟨j,u,a,r,t⟩
      have w' : S.height j ≠ n := fun b => by
        have y := hz.symm.trans ((q j).mpr ⟨a,r,b⟩)
        contradiction
      exact ⟨j,u,a,r,by omega⟩
    obtain ⟨a,r,t⟩ := (q i).mp hz
    change (∀ b, b ∈ inl i :: (descending l (buckets w₀ S h).val n).val ↔ _) ∧
      List.Pairwise _ (inl i :: (descending l (buckets w₀ S h).val n).val)
    refine ⟨fun b => ?_,List.pairwise_cons.mpr ⟨?_,p⟩⟩
    · rw [List.mem_cons,e]
      constructor
      · rintro (rfl|⟨j,u,s,g,o⟩)
        · exact ⟨i,rfl,a,r,by omega⟩
        exact ⟨j,u,s,g,by omega⟩
      rintro ⟨j,u,s,g,o⟩
      by_cases m : S.height j = n
      · have x := Crane.unique (w:=w) (s.trans a.symm) (m.trans t.symm)
        exact .inl (u.trans (congrArg inl x))
      exact .inr ⟨j,u,s,g,by omega⟩
    intro b m
    obtain ⟨j,rfl,_,_,o⟩ := (e b).mp m
    exact show S.height j < S.height i by omega

theorem ordered (w₀ : Axis U) (l : List U) : Crown S h l (order w₀ l S h).val := by
  obtain ⟨e,p⟩ := part (w:=w) w₀ l _ le_rfl
  refine ⟨fun b => ?_,p⟩
  rw [order,bind_val,e]
  have z (i : U) : S.height i < w₀.len := by rw [w₀.length_eq];exact height_lt (w:=w) i
  simp only [z,and_true]

end
end FastLDMI.Heron
