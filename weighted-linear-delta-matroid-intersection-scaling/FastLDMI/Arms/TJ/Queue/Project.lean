import FastLDMI.Arms.TJ.Queue.Fiber

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Shield

variable {G : TF.Book V K W.length} {mask : ℕ → Bool}

theorem transformed (y : Many.Rule h B s ∅ m l C F pick)
    (a : Repair s (erased D m s) F G mask) :
    Many.Rule h B s ∅ m l C G pick := by
  have t := a.equivalent
  refine ⟨y.count,?_,by simp [blank,erased],
    fun r b z => y.miss _ b ((t.silent r).mp z),?_,?_,?_,?_⟩
  · intro i
    cases e : mask i.val with
    | true => exact (a.zero i e).mono (filter_subset ..)
    | false => rw [a.same i e];exact y.inside i
  · intro i
    obtain ⟨r,w,z⟩ := y.usable i
    exact ⟨r,w,(t.start r i).mpr z⟩
  · intro i;rw [a.pick];exact y.pick i
  · intro r b i z;rw [a.pick];exact y.first r b i ((t.start r i).mp z)
  intro r b i z
  rw [a.pick]
  exact y.best r b i ((t.start r i).mp z)

def Uniform (B : Matrix V V K) (s : Finset V) (l : List V)
    (C : V → V → K) (F : TF.Book V K n) :=
  ∀ q, Colors B s q → (∀ j ∈ l, Mono s q (C j)) → ∀ p, Mono s q (F.arm p)

theorem Table.correct [DecidableEq K] (p : Queue.Table h B s l C v z L J T π H W F)
    (d : Axis V) (m : V → V) (b : Names π J H z W F pick)
    (q : Shield.Image (erased D m s) v a)
    (w : Chosen (push A a) W mask) (u : Queue.Uniform B s l C F) :
    ∃ G : TF.Book V K W.length, Repair s (erased D m s) F G mask ∧
      Many.Rule h B s ∅ m l C G pick ∧ Hidden (erased D m s) G mask ∧
      Queue.Uniform B s l C G := by
  have t := w.audit (above_image q) p.sheet (p.usable d)
  obtain ⟨G,y⟩ := Shield.fix p.inside t
  have r := transformed (p.rule d m b) y
  have h := many_frame (D:=erased D m s) (filter_subset ..) (p.dim d) r.inside
    (fun x => r.miss x (by simp [blank,erased]))
  exact ⟨G,y,r,hidden h (y.equivalent.audit t) y.zero,
    fun q e a i => y.grade i q (u q e a)⟩

end Queue

end
end FastLDMI.Arms.TJ
