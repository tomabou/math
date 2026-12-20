import LDMI.Tick

/-! A search costs at most one growing iteration per active point.
An exhausted or successful iteration leaves the accumulator unchanged.
The final readout repeats the test, so no uncharged early exit is needed. -/
open Finset
namespace LDMI
abbrev Report (V K W : Type*) := State V K W × Wood V × Option (Finset V)

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {t T : Wood V} {x y i j k h b u v g : V} {z : Site V} {U : V → Menu V}
  {ρ : Mat V W} {base : V} {w : Sweep V} {n : ℕ}
set_option linter.unusedSectionVars false

def Sweep.start (w : Sweep V) (f : Frame V) (r : State V K W) (z : Site V)
    (U : V → Menu V) : Wood V :=
  ⟨U,z.roots r f,∅,∅,id,id,id,z.roots r f,w.lt⟩

structure Launch (I : Problem V K W) (r : State V K W) (z : Site V) (U : V → Menu V) : Prop
    extends Focus I r z where
  roomSize : Space I r z
  menus : Equipped I.f r U (z.labels r)
  positive : ∀ i ∈ z.top r, 0 < r.d.q i
  run : z.running r

theorem Launch.forest (a : Launch I r z U) (w : Sweep V) :
    Forest I r z (w.start I.f r z U) := by
  refine ⟨a.toFocus,a.roomSize,a.menus,rfl,empty_subset _,empty_subset _,
    fun i hi _ => a.positive i hi,?_,?_,w.ordered _,?_⟩
  · intro k hk
    simp only [Wood.mem_nodes,Sweep.start,notMem_empty,or_false] at hk
    refine ⟨?_,?_,?_⟩
    · simp [Sweep.start,Wood.area]
    · simp [Sweep.start,Wood.area,Wood.bucket,Wood.output,Wood.fwd,Menu.point,hk]
    · simp [Sweep.start,Wood.bucket,Wood.output,Wood.fwd,Menu.point,Sweep.lt]
  · intro i hi; exact ⟨mem_union_left _ hi,(Wood.center ..)⟩
  intro i hi; exact False.elim (notMem_empty _ hi)

theorem Launch.nonempty (a : Launch I r z U) : (z.roots r I.f).Nonempty := by
  cases z
  · exact a.run
  exact singleton_nonempty _

variable [DecidableEq K]
namespace Sweep
variable (w : Sweep V) (base : V) (f : Frame V) (z : Site V)

def scanStep (_ : ℕ) (p : Scene V K W) : Scene V K W :=
  (w.tick base f z p.1 p.2.1 p.2.2).elim id (fun _ => p)

def readout (p : Scene V K W) : Report V K W :=
  (p.1,p.2.2,(w.tick base f z p.1 p.2.1 p.2.2).elim (fun _ => none) id)

def search (r : State V K W) (U : V → Menu V) : Report V K W :=
  let a := (r,r.d.distance,w.start f r z U)
  w.readout base f z (descend (w.scanStep base f z) (Fintype.card V) a)
end Sweep

structure Searched (I : Problem V K W) (r : State V K W) (z : Site V)
    (U : V → Menu V) (p : Report V K W) : Prop where
  path : ∃ t, t.seen = ∅ ∧ t.guide = U ∧ Stages I z r t p.1 p.2.1
  answer : Answer I p.1 z p.2.1 p.2.2

namespace Searched
variable {p : Report V K W} (a : Searched I r z U p)
include a
theorem forest : Forest I p.1 z p.2.1 := by obtain ⟨_,_,_,e⟩ := a.path; exact e.after
theorem roots : p.1.S = r.S := by obtain ⟨_,_,_,e⟩ := a.path; exact e.req
end Searched

theorem Sweep.frozen {p : Option (Finset V)} (a : w.tick base I.f z R ρ T = Sum.inr p) (n : ℕ) :
    descend (w.scanStep base I.f z) n (R,ρ,T) = (R,ρ,T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descend]
    have h : w.scanStep base I.f z n (R,ρ,T) = (R,ρ,T) := by
      simp [scanStep,a]
    rw [h]; exact ih

theorem Sweep.search_aux (w : Sweep V) (base : V)
    (s : Stages I z r t R T) (q : Cache I.f R ρ) (e : t.seen = ∅) (g : t.guide = U)
    (run : z.running r) (fuel : Fintype.card V < n + T.active.card) :
    Searched I r z U (w.readout base I.f z (descend (w.scanStep base I.f z) n (R,ρ,T))) := by
  induction n generalizing R ρ T with
  | zero => have := card_le_univ T.active; omega
  | succ n ih =>
    have next := q.tick s.after w base (s.running run)
    cases a : w.tick base I.f z R ρ T with
    | inl p =>
      rw [a] at next
      obtain ⟨H,σ,F⟩ := p
      obtain ⟨st,cache⟩ := next
      rw [descend,show w.scanStep base I.f z n (R,ρ,T) = (H,σ,F) by simp [scanStep,a]]
      exact ih (s.snoc st) cache (by have : T.active.card < F.active.card := st.progress; omega)
    | inr p =>
      rw [a] at next
      rw [w.frozen (I := I) a (n+1)]
      simp only [readout,a,Sum.elim_inr,id_eq]
      exact ⟨⟨t,e,g,s⟩,next⟩

theorem Launch.search (a : Launch I r z U) (w : Sweep V) (base : V) :
    Searched I r z U (w.search base I.f z r U) := by
  have ne := card_pos.mpr a.nonempty
  exact w.search_aux base (.refl (a.forest w)) (Cache.build r I.f) rfl rfl a.run
    (by change _ < _ + (z.roots r I.f).card; omega)

end LDMI
