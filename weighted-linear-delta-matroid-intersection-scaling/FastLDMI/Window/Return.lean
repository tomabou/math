import FastLDMI.Window.Reorder

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}

namespace Reorder
variable (w : Reorder s r q) (h : s.Closed M) {z : V → K} {F : V → V → K}
include w h

theorem recover (v : Touch q (r n) (permanent s D c f) a) :
    (Touch s.rank n (provisional s c f) a ∧ r (s.rank a) = q a) ∨
    ∃ j, Touch q (r n) (permanent s D c f) j ∧ extra s j ∧ q j ≤ q a := by
  by_cases p : extra s a
  · exact .inr ⟨a,v,p,le_rfl⟩
  have e := w.normal _ p
  have k : Present s.rank n a :=
    ⟨(w.live _).mpr v.1.1,w.mono.le_iff_le.mp (e.ge.trans v.1.2)⟩
  by_cases eq : provisional s c f a = permanent s D c f a
  · exact .inl ⟨⟨k,ne_of_eq_of_ne eq v.2⟩,e.symm⟩
  cases a with
  | none => exact (eq rfl).elim
  | some i =>
    obtain ⟨j,u,a,t⟩ := w.shift h k.1 f c eq
    have b := (inserted h u).2.1
    have l := t.le.trans e.ge
    exact .inr ⟨some j,⟨⟨(w.live _).mp b,l.trans v.1.2⟩,a⟩,u,l⟩

theorem comparison (d : V → ℕ) (P : Finset V) (z : V → K) (F : V → V → K) (n : ℕ) :
    Insert d (r ∘ s.rank) q (inZone s.rank n (fun y => provisional s (z y) (F y)) P)
      (Extras s q (r n) (fun y => permanent s D (z y) (F y)) P)
      (inZone q (r n) (fun y => permanent s D (z y) (F y)) P) := by
  refine ⟨fun _ k => k.1,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨m,t⟩
    rcases w.send h t with ⟨v,l⟩|⟨j,v,e,x⟩
    · exact .inl ⟨⟨m,v⟩,l⟩
    exact .inr ⟨(i,j),⟨⟨m,v⟩,e⟩,fun u => x.not_ge (u.2 rfl)⟩
  · rintro ⟨i,a⟩ ⟨m,t⟩
    rcases w.recover h t with ⟨v,l⟩|⟨j,v,e,x⟩
    · exact .inl ⟨(i,a),⟨m,v⟩,le_rfl,fun _ => l.le⟩
    exact .inr ⟨(i,j),⟨⟨m,v⟩,e⟩,le_rfl,fun _ => x⟩

theorem restore {u v : Option (V × Option V)} (p : Function.Injective d)
    (a : Gold s.rank n (fun y => provisional s (z y) (F y)) P d u)
    (b : Best d q (Extras s q (r n) (fun y => permanent s D (z y) (F y)) P) v) :
    Gold q (r n) (fun y => permanent s D (z y) (F y)) P d
      (preferred d (r ∘ s.rank) q u v) :=
  gold_iff.mpr ((w.comparison h d P z F n).join p
    ((gold_iff.mp a).mono w.mono.monotone) b)

end Reorder

end
end FastLDMI.Gliding
