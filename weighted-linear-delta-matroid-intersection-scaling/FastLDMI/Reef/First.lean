import FastLDMI.Reef.Rank

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}


variable {g : E → K} {D : Type} {x' : D} {j₀ : D → K} {h : E → D}
omit [DecidableEq K]

theorem First.exists (u : ¬Hush g l) : ∃ e, First g e l := by
  induction l with
  | nil => exact (u hush_nil).elim
  | cons i t ih =>
    by_cases z : g i = 0
    · obtain ⟨e,r,s,y,v,w⟩ := ih (fun g => u (hush_cons.mpr ⟨z,g⟩))
      exact ⟨_,i::r,s,by rw [y];rfl,hush_cons.mpr ⟨z,v⟩,w⟩
    exact ⟨i,[],_,rfl,hush_nil,z⟩

theorem First.unique {e' : E} (b : First g e l) (c : First g e' l) : e = e' := by
  induction l with
  | nil => simpa using b.mem
  | cons i t ih =>
    rw [←List.singleton_append,First.append] at b c
    rcases b with b|⟨d,b⟩ <;> rcases c with c|⟨u,c⟩
    · exact (List.mem_singleton.mp b.mem).trans (List.mem_singleton.mp c.mem).symm
    · exact (b.ne (u _ b.mem)).elim
    · exact (c.ne (d _ c.mem)).elim
    exact ih b c

theorem hush_map (q : ∀ e, j₀ (h e) = g e) : Hush j₀ (l.map h) ↔ Hush g l :=
  ⟨fun z e m => (q e).symm.trans (z _ (List.mem_map_of_mem m)),fun z e m => by
    obtain ⟨j,u,rfl⟩ := List.mem_map.mp m;rw [q,z _ u]⟩

theorem first_map (q : ∀ e, j₀ (h e) = g e) :
    First j₀ x' (l.map h) ↔ ∃ e, x' = h e ∧ First g e l := by
  constructor
  · intro u
    obtain ⟨e,f⟩ := First.exists (g := g) (l := l)
      (fun z => u.ne ((hush_map q).mpr z _ u.mem))
    refine ⟨_,u.unique ?_,f⟩
    obtain ⟨r,s,k,w,y⟩ := f
    exact ⟨r.map h,s.map h,by simp [k],(hush_map q).mpr w,by rwa [q]⟩
  rintro ⟨e,rfl,r,s,k,w,y⟩
  exact ⟨r.map h,s.map h,by simp [k],(hush_map q).mpr w,by rwa [q]⟩

theorem leading {b : Label I K} {q : List (Label I K)} :
    First (fun r : Label I K => r.2.f.val ρ) b q ↔ Leading ρ b q := by
  constructor
  · classical
    rintro ⟨r,t,rfl,u,z⟩
    exact Cull.Result.prepend u (.head z)
  intro y
  induction y with
  | head v => exact ⟨[],_,rfl,hush_nil,v⟩
  | @skip l a d _ ih =>
    obtain ⟨r,s,rfl,u,z⟩ := ih
    exact ⟨a::r,_,rfl,hush_cons.mpr ⟨d,u⟩,z⟩


end
end FastLDMI.Reef
