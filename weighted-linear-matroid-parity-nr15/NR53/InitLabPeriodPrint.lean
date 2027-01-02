import NR53.InitLabPeriodChild
import NR53.InitLabPeriodAssembly

/-! The positive cut edge retains its original operator, all child shelves and its stretch at every positive length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}

theorem Verified.at_cut (q : Verified x C root s) (c : Cut x D d j) :
    let L := cell x d j
    let t := lengthAt (x.2 j.val) d
    ∃ (P : FamilyOut F (Fin n)) (v : Fin n → Fin n → F) (B : Plate F n),
      Shelf s (outside x d) (past x d) j L P ∧
      Phys.Tree C root (past x d) j L v ∧
      Phys.Reader.Past (past x d) (leafPrice n x) (outside x d) j L ∧
      0 < t ∧ (∀ i ∈ L, (past x d i).1 = t) ∧
      (∀ i ∈ L, outside x d i = stretch B.price j (t:ℤ) i) ∧
      (∀ i ∈ L, B.price i = outside x (d+1) i) ∧
      B.Points (past x d) L ∧ B.Inside s j L P ∧
      (∀ k ∈ centers B.pin L, Shelf s B.price B.old k (B.cell k) (B.parts k)) ∧
      (∀ a : ℕ, 0 < a → Realizes (stretch B.price j (a:ℤ)) s P (stars F j L)) := by
  obtain ⟨P₀,v,g,f,y⟩ := q.branch c.held
  have l := length_pos (q.heights j) c.edge
  have h := g
  cases g with
  | flat _ _ z _ =>
    rw [length_past x j,z _ c.held] at l
    omega
  | @high _ _ _ _ _ B t _ _ _ len same points info low _ valid =>
    dsimp only
    rw [length_past x j,len _ c.held]
    exact ⟨_,_,B,h,f,y,by rwa [length_past x j,len _ c.held] at l,len,same,
      fun i b => inside_price b _ (len i b) (same i b),points,info,low,valid⟩

end

/-! Reading the actual cut card yields its child structure together with a valid unit-length lift and the samples of the original matrix. -/
section
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Spin Phys.Reader
variable {d : Plate F n} {P Q : FamilyOut F (Fin n)} {h h' : Fin n → Pile F}
  {parts : Fin n → FamilyOut F (Fin n)} {S : Set (Fin n)}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}

structure Extract (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) (k : ℕ) (j : Fin n)
    (d : Plate F n) (P Q : FamilyOut F (Fin n)) (α : Spin.Structure (Fin n))
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (u : Fin n → Fin n → F) : Prop where
  member : j ∈ cell x k j
  points : d.Points (past x k) (cell x k j)
  info : d.Inside s j (cell x k j) P
  price : ∀ i ∈ cell x k j, d.price i = outside x (k+1) i
  size : ∀ i ∈ cell x k j, (past x k i).1 = lengthAt (x.2 j.val) k
  loaded : Shelf s (outside x k) (past x k) j (cell x k j) P
  raw : Phys.Tree C root (past x k) j (cell x k j) u
  zone : α.zone = cell x k j
  grouping : respects root α
  built : Spin.Built false α (leafPrice n x) d.price s Q B
  parallel : Parallel Q (joinedFamily d (cell x k j) d.parts)
  unit : Realizes (stretch d.price j 1) s
    (Spin.installed Q d.price (wall d (cell x k j)) j (vector j d (cell x k j)))
    (stars F j (cell x k j))
  sample : Samples (cell x k j)
    (B.trans (liftAt (wall d (cell x k j)) j (vector j d (cell x k j)) (pinned info member))) u C

set_option maxHeartbeats 900000 in
theorem Verified.cut_inner (q : Verified x C root s) (c : Cut x D k j) :
    ∃ d P Q α B u, Extract x C root s k j d P Q α B u := by
  obtain ⟨P,u,d,g,a,f,pos,e,l,inside,w,v,y,r⟩ := q.at_cut c
  obtain ⟨u',h⟩ := a.opened w v
  have m := joined (a:=d.pin) (S:=centers d.pin (cell x k j)) (T:=d.parts) q.odd
    (fun i z => printed_shelf q.pairs q.odd (y i z) (h.trees _ z) (f.previous w v e l z))
    (fun i z => (y i z).real q.odd)
  rw [Phys.Reader.cells v] at m
  obtain ⟨α,Q,B,zone,m,b,h₀,y₀⟩ := m
  have t : 0 < (lengthAt (x.2 j.val) k : ℤ) := by exact_mod_cast pos
  have u₀ := earlier_span q.odd (wall_law v) (approved v) t
    b.good.sound (relation b zone h₀ v) (r _ pos)
  exact ⟨d,P,Q,α,B,u,c.held,w,v,inside,e,g,a,zone,m,b,h₀,
    installed_valid q.odd (wall_law v) (approved v) b.good.sound u₀ (by decide),
    local_sample h v y₀ c.held⟩

end

end NR53.Branched.Rescan.Period
