import FastLDMI.Global.Concrete.Chain

/-! # Range assertions hold throughout every scaling run -/

namespace FastLDMI.Scaling.Driver
open Task
noncomputable section
namespace Shield
variable {X S : Type} {n W m k t : Nat} {P : Routines X S m}
  {c : Fin m → Int} {x : X} {u v : Stage X S m}

theorem local_det {A B : Type} {f : A → B} (p : Code f) :
    Task.Deterministic p.run := by
  rintro x y z a b ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem prep_det : Task.Deterministic (prep X m) := by
  apply Task.Deterministic.seq
  · apply Task.Deterministic.save
    apply Task.Deterministic.seq
    · exact local_det _
    apply Task.Deterministic.loop
    exact local_det _
  exact local_det _

theorem place_det : Task.Deterministic (place X m) := by
  apply Task.Deterministic.seq
  · apply Task.Deterministic.save
    apply Task.Deterministic.seq
    · exact local_det _
    apply Task.Deterministic.loop
    exact local_det _
  exact local_det _

theorem booted (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (r : Task.seq (Task.seq (prep X m) (place X m)) (boot P) (x,n,c) u t) :
    Holds n W c u.1 := by
  rcases r with ⟨p,_,_,⟨a,_,_,t,r,rfl⟩,g,rfl⟩
  obtain ⟨_,start,_⟩ := prep_run x c hn
  obtain ⟨e,_⟩ := prep_det t start
  subst a
  obtain ⟨k,h,f,_,tr,_⟩ := place_run x (reset n) (amplified n c) (k:=horizon n W)
    (fun i => fits_horizon (amplified_bound (hc i)))
  obtain ⟨e,_⟩ := place_det r tr
  subst p
  rw [boot_preserves g]
  exact ⟨k,h,rfl,rfl,fun i => sign_correct (f i)⟩

def checked (n W : Nat) (c : Fin m → Int) (P : Routines X S m) : Task (Arg X m) S :=
  Task.seq (Task.seq (Task.seq (Task.seq (prep X m) (place X m)) (boot P)) (Chain n W c P))
    (finishCode X S m).run

/-- Arbitrary finite runs, including costs and all intervening digit
calls, satisfy the range and divisibility assertions. The proof is
independent of the digit solver's output and determinism. -/
theorem exact_run (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) {s : S} :
    solve P (x,n,c) s t ↔ checked n W c P (x,n,c) s t := by
  constructor
  · rintro ⟨v,_,_,⟨u,_,_,a,r,rfl⟩,g,rfl⟩
    exact ⟨v,_,_,⟨u,_,_,a,recheck hn hc (booted hn hc a) r,rfl⟩,g,rfl⟩
  rintro ⟨v,_,_,⟨u,_,_,a,r,rfl⟩,g,rfl⟩
  exact ⟨v,_,_,⟨u,_,_,a,r.erase,rfl⟩,g,rfl⟩

end Shield

end
end FastLDMI.Scaling.Driver
