import FastLDMI.Audit.Sites.DirectZone
import FastLDMI.Audit.Sites.Machine
import FastLDMI.Audit.Sites.Impulse

/-!
The two implementations of a scattered site agree at every charged
consumer here. In particular replacing a denotational descriptor by
one built from arbitrary stale storage maintains both future callbacks
of the resulting engines and the time taken to install them.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ

structure Stored (A Z : Card V K) : Prop where
  keys : Z.keys = A.keys
  pivot : Z.pivot = A.pivot
  normal : AgreeRows A.keys.rows A.normal Z.normal

variable {A Z : Card V K} {D : Finset V} {u : V → V} {l : List V}

theorem stored (z : Audit.Sparse.Buffer V) (old : V → K) (p : Fin n → V)
    (R : FastLDMI.Scan.State (Fin n) K) (y : Fin n → K) (i : Fin n) :
    let t := cardAt z p R y i
    let q := rawCard z old p R y i
    q.time = t.time ∧ Stored t.result q.result := by
  obtain ⟨a,b,c,e⟩ := rawCard_exact z old p R y i
  exact ⟨a,b,c,fun j w => (e j (b.symm ▸ w)).symm⟩

omit [DecidableEq V] [Field K] in
theorem Stored.replace (v : Stored A Z) : Z = A.withRow Z.normal := by
  cases A
  cases Z
  simp only [Card.withRow,Card.mk.injEq,and_true]
  exact ⟨v.keys,v.pivot⟩

variable [DecidableEq K]

theorem Stored.normalize (v : Stored A Z) (B : Matrix V V K) (xs : List V) (D : Finset V) :
    let y := normalizeCard B xs D A
    let z := normalizeCard B xs D Z
    z.time = y.time ∧ Stored y.result z.result := by
  rw [v.replace]
  obtain ⟨a,b,c,e⟩ := normalized_local v.normal B xs D
  exact ⟨a.symm,b.symm,c.symm,e⟩

variable [Fintype V] {E : TF.Engine V K} {ol : TF.AxesOrder} {o : Extended.Reply V K}

theorem Stored.build (v : Stored A Z) (c : Fintype.card V ≤ 2^k) (a : InFrame d h B A.label)
    (q : TF.Build ol B (DNS.splitter d h B k) A.label.site E m) :
    BuildRows ol h B k Z.label E m ∧ Reads A.label.site.zone E := by
  obtain ⟨p,t⟩ := ((build_iff c a).mp q).locality c a
  rw [v.replace]
  exact ⟨t Z.normal v.normal,p⟩

theorem Stored.plant (v : Stored A Z) (z : Audit.Sparse.Buffer V) (c : Fintype.card V ≤ 2^k)
    (a : Ready d A.keys.rows) (e : Indexed A.keys) (g : Input h B A.label.site D u)
    (bit : V → Bool) (b : ∀ i, bit i = true ↔ i ∈ D)
    (q : Extended.machine d k (h,B,A.label.site,D,u) o m) :
    PlantKeys z h B k D bit u Z.label (.keyed Z.keys) o m ∧ Reads A.label.site.zone o.api := by
  have r : PlantRows h B k D u A.label o m := (single_iff (A:=A.label) a).mp q
  obtain ⟨⟨_,p⟩,t⟩ := r.locality c a g
  rw [v.replace]
  exact ⟨plant_keys z b (t Z.normal v.normal) _ e.shows,p⟩

end FastLDMI.Audit.Sites
