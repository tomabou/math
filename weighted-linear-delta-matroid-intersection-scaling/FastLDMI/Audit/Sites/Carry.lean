import FastLDMI.Audit.Sites.Mesh
import FastLDMI.Audit.Sites.Line
import FastLDMI.Audit.Sites.Zone

/-!
The strip engine uses a sparse list for both columns. The list can
contain entries with zero coefficients. Even if a cell read encounters
a stale value, it does not affect either aggregate or the operation
count. The clock of the list loop is independent of the coefficients.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open TS2.Strip Polar
variable {I : Type} {U : I → Finset V} {A : Bank I V K} {f g r : V → K}

omit [DecidableEq V] in
theorem rope_time (x : Rope V K) (f g : V → K) :
    (dot f x).time = (dot g x).time := by
  suffices (Pulse.roll x (readCell f) (0,0) add).time =
      (Pulse.roll x (readCell g) (0,0) add).time by
    change 5 + (Pulse.roll x (readCell f) (0,0) add).time =
      5 + (Pulse.roll x (readCell g) (0,0) add).time
    rw [this]
  induction x with
  | nil => rfl
  | cons i x ih =>
    change 1+1+1+1+28+1+(Pulse.roll x (readCell f) (0,0) add).time+1+24 =
      1+1+1+1+28+1+(Pulse.roll x (readCell g) (0,0) add).time+1+24
    rw [ih]

variable [Fintype V]

theorem rope_equal {x : Rope V K} (q : Valid B s x) (v : ∀ i ∈ s, f i = g i) :
    dot f x = dot g x := by
  apply pulse_eq _ (rope_time ..)
  rw [dot_val,dot_val]
  rcases s.eq_empty_or_nonempty with e|a
  · rw [q.empty.mpr e];simp [TS2.Strip.one,two]
  have p (r : V → K) (h : Supp s r) : f ⬝ᵥ r = g ⬝ᵥ r := by
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    by_cases b : i ∈ s
    · rw [v _ b]
    rw [h i b,mul_zero,mul_zero]
  rw [p _ (q.twin a).left,p _ (q.twin a).right]

theorem carry_local {X : Label V K} (a : Solved B U X.site.zone A)
    (e : AgreeRows X.rows X.normal g) (F : Lookup I V K) (i : I) (x : Rope V K)
    (p : Cache V K) :
    carry B F i x (X.site,A) p = carry B F i x ((X.withRow g).site,A) p := by
  have h : dot X.normal (A i) = dot g (A i) :=
    rope_equal (a i) fun j b => e j (List.mem_toFinset.mp (mem_inter.mp b).2)
  dsimp only [carry,Label.withRow,Label.site]
  have w (r : K × K) :
      p.next X.normal (B X.pivot) r x (A i) = p.next g (B X.pivot) r x (A i) := by
    simp only [Cache.next,Cache.mix,h]
  apply pulse_eq <;>
    simp only [Pulse.bind_val,Pulse.bind_time,Pulse.ref_val,Pulse.ref_time,
      Pulse.fst,Pulse.snd,Pulse.read,w]

end FastLDMI.Audit.Sites
