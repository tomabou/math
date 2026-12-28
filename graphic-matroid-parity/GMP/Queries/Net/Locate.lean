import GMP.Queries.Net.Pick

/-!
# Searching all closed walks

The caller keeps one read-only view for evaluating actual entries.
A negative answer is a reduction to the marked rows, represented by
the current snapshot. A positive answer is an actual active row.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Bit Label positions)

variable {A X S Z Y : Type}

abbrev Machine (Z S A Y : Type) := (Z × S) × Y → Run ((Z × S) × Maybe A)

def combine (a : Seek Z X Y) (p : Picker S X A) (b : A) :
    Machine Z S A Y :=
  fun z =>
  Cost.bind (frame a (z.1.2,z.1.1,z.2)) fun r =>
  branch (ret r.2.2.1)
    (fun _ =>
      let u := frame p (r.2.1,r.1,r.2.2.2)
      (((u.1.1,u.1.2.1),u.1.2.2),u.2))
    (fun _ => ret ((r.2.1,r.1),false,b))

theorem combine_checked {a : Seek Z X Y} {p : Picker S X A}
    (u : Checked Bit a) (v : Checked Bit p) (x : Scalar Bit X) (y : Scalar Bit A)
    (b : A) : Checked Bit (combine a p b) := by certify_cost

structure Reduces (U P : Multiset A) (r : A → Bit) (z : Maybe A) : Prop where
  sound : z.1 = true → z.2 ∈ U ∧ r z.2 ≠ 0
  complete : z.1 = false → (∀ x ∈ P, r x = 0) → ∀ x ∈ U, r x = 0

theorem Reduces.finish {U P : Multiset A} {r : A → Bit} {z : Maybe A}
    (a : Reduces U P r z) (q : Maybe A) (b : Located (fun x => x ∈ P ∧ r x ≠ 0) q)
    (sub : ∀ x ∈ P, x ∈ U) :
    Located (fun x => x ∈ U ∧ r x ≠ 0) (if z.1 then z else q) := by
  split
  · next h => exact ⟨a.sound,fun _ _ => h⟩
  · next h =>
    refine ⟨fun k => ⟨sub _ (b.sound k).1,(b.sound k).2⟩,?_⟩
    rintro x ⟨hx,e⟩
    by_contra miss
    apply e
    apply a.complete (Bool.eq_false_iff.mpr h) _ _ hx
    intro y hy
    by_contra ne
    exact miss (b.complete _ ⟨hy,ne⟩)

variable {M N F h d c : ℕ} {rate : ℕ → ℕ}
  {v : Multiset (Row A)} {t : Keys.Test (Label d A) Y}
  {u : Snapshot d A} {s : Network d A} {q : Reader S A} {z : S}

def locate (d : ℕ) (t : Keys.Test (Label d A) Y) (b : A) (q : Reader S A) :
    Machine (Network d A) S A Y :=
  combine (seek d t (pad d b)) (pick d q) b

theorem locate_checked (a : Scalar Bit A) (w : Keys.Index.Works (viewTest t) rate)
    (k : Checked Bit q) (b : A) : Checked Bit (locate d t b q) :=
  combine_checked (seek_checked a w _) (pick_checked a k d) (label_scalar a d) a b

theorem combine_spec {Z : Type} {a : Seek Z (Label d A) Y} {z₀ : Z}
    {r : A → Bit} {P : Multiset A} {y : Y} {cost : ℕ}
    (hit : (a (z₀,y)).1.1 = z₀) (resp : Response d v P r (a (z₀,y)).1.2)
    (limit : (a (z₀,y)).2 ≤ cost)
    (reader : Tests q z r (expand original v) c) (b : A) :
    let u := combine a (pick d q) b ((z₀,z),y)
    u.1.1 = (z₀,z) ∧ Reduces (expand original v) P r u.1.2 ∧
    u.2 ≤ cost + 2^d*(c+2) := by
  simp only [combine,frame,Cost.bind,branch,ret,hit]
  have eq := work_eq c d
  cases e : (a (z₀,y)).1.2.1
  · exact ⟨rfl,⟨by simp,fun _ => resp.reduce e⟩,by change (a (z₀,y)).2 + 1 + 1 ≤ _; omega⟩
  · obtain ⟨x,hx,nz⟩ := resp.witness e
    have active := resp.active e
    have k := reader.one.each d _ active
    let m := pick d q (z,(a (z₀,y)).1.2.2)
    have out : Located _ m.1.2 := k.2.1
    have tm : m.2 ≤ work c d := k.2.2
    refine ⟨Prod.ext rfl k.1,⟨fun p => ⟨active _ (out.sound p).1,(out.sound p).2⟩,?_⟩,?_⟩
    · intro miss
      have h : m.1.2.1 = false := miss
      have := out.complete x ⟨hx,nz⟩
      simp [h] at this
    · change (a (z₀,y)).2+(0+m.2+1)+1 ≤ _
      omega

theorem Valid.locate (g : Valid M F N h d t 0 u s v)
    (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F)
    (l : Legal M F 0 N original v) (cover : N ≤ F^d)
    {p : ℕ → A → Y → Bit} (ok : reports d t p) :
    ∃ now : Snapshot d A, Carries M d s u now ∧
      (members d original now).card + N*F ≤ N*F*2^d ∧
      (∀ x ∈ members d original now, x ∈ expand original v) ∧
      ∀ (b : A) (y : Y) (r : A → Bit) (pot : ℕ → Bit),
        Raw v r (fun x => p h x y) pot → Tests q z r (expand original v) c →
        let a := Net.locate d t b q ((s,z),y)
        a.1.1 = (s,z) ∧ Reduces (expand original v) (members d original now) r a.1.2 ∧
        a.2 ≤ rate h+3 + 2^d*(c+2) := by
  obtain ⟨now,a,e,r,run⟩ := g.answer w pos l cover ok
  refine ⟨now,a,e,r,?_⟩
  intro b y r pot raw tests
  have f := run (pad d b) y r pot raw
  exact combine_spec f.1 f.2.1 f.2.2 tests b

end GMP.Queries.Net
