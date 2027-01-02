import NR15.Frost.Reuse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

theorem Ice.depth (q : Ice b h j L ρ v) (m : i ∈ L) : ρ i ≤ (h i).2.1 := by
  cases q with
  | leaf e => rw [(e _ m).2];omega
  | warm e => exact (e _ m).le
  | cold e => exact (e _ m).2.le

structure Adjust (a c : Deck F n) (act : Fin n → Prop) : Prop where
  inside : ∀ i j, a.pin i = a.pin j → c.pin i = c.pin j
  fixed : ∀ i j, c.pin i = c.pin j → (act i ↔ act j)
  up : ∀ i, act i → Raised a c i
  off : ∀ i, ¬act i → Still a c i

variable {act : Fin n → Prop}

theorem Adjust.idle (r : Adjust a c act) (k : ¬act i) :
    {j | c.pin j = c.pin i} = {j | a.pin j = a.pin i} := by
  ext j
  refine ⟨fun p => ?_,fun t => r.inside _ _ t⟩
  exact ((r.off j (mt (r.fixed _ _ p).mp k)).1.symm).trans (p.trans (r.off _ k).1)

theorem Adjust.child (r : Adjust a c act) (k : act i) :
    link c.pole i = a.pin i ∧
      sub c.pole {j | c.pin j = c.pin i} (link c.pole i) = {j | a.pin j = a.pin i} := by
  have s (i) (h : act i) : link c.pole i = a.pin i := by rw [link,(r.up i h).head,tag_fin]
  refine ⟨s i k,?_⟩
  ext j
  constructor
  · rintro ⟨u,v⟩
    exact (s j ((r.fixed _ _ u).mpr k)).symm.trans (v.trans (s i k))
  intro u
  have x := r.inside _ _ u
  exact ⟨x,(s j ((r.fixed _ _ x).mpr k)).trans (u.trans (s i k).symm)⟩

theorem Adjust.push (r : Adjust a c act) (e : Frozen b a.pole a.pin ρ v) :
    Frozen b c.pole c.pin ρ v := by
  intro i
  by_cases t : act i
  · have p (j) (u : c.pin j = c.pin i) := (r.fixed _ _ u).mpr t
    refine .warm (fun j u => ?_) (fun j u => ?_)
    · have d := (e j).depth (i:=j) rfl
      exact d.trans_lt (by change high a j < high c j; rw [(r.up _ (p j u)).equ.1];exact Nat.lt_succ_self _)
    obtain ⟨g,h⟩ := r.child (p j u)
    rw [show {k | c.pin k = c.pin i} = {k | c.pin k = c.pin j} by rw [show c.pin j = _ from u],h,g]
    refine (e j).reuse ?_ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    intro k x
    have y := (r.up k ((r.fixed k j (r.inside _ _ x)).mpr (p j u))).prev
    exact ⟨y.height,y.cells⟩
  rw [r.idle t,(r.off i t).1]
  refine (e i).reuse ?_ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
  intro k x
  have y := (r.off k (mt (r.fixed _ _ (r.inside _ _ x)).mp t)).2.symm
  exact ⟨congrArg Prod.fst y,fun o _ => congrArg (fun a => a.2 o) y⟩


end NR15.Frost
