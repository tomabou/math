import NR15.Tier.TmWitness
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}

variable {k' : Fin n} {target : Prop}

variable {hand : Bool} {o : State F} {b : ℕ} {a : Arc F}
  {α β : ℤ} {γ : F} {y : Forecast F}

variable {z : Agenda F} {e : ℕ}
local notation "z₀" => report σ hand A o b a β γ

variable {cards : Fin n → Agenda F}

variable {cap goal : ℕ}
variable {N : Matrix (Fin n) (Fin n) F} {origin : Cabinet F}
  {pairs : Fin n → Fin n × Fin n}
local notation "pp" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst origin))))

variable {count date : ℕ → ℕ} {u₀ v₀ w₀ : Pile F}
  {i₀ j₀ k₀ r₀ : ℕ}
variable {originPin : ℕ}
local notation "id₀" => Prod.fst (pairs k)
local notation "slot₀" => bookSpine origin (Prod.fst (pairs k)) k h (cards k) count

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}
variable {route₀ : Route} {idx : Index}
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))

theorem underlying (x : Cabinet F) (m : Outer rx color h i j) : Outer R color h i j :=
  ⟨⟨m.left,m.right,m.diff,m.only⟩,m.fst,m.snd,m.other⟩

theorem Exact.term_eq (e : Exact R x color h K B) (i : Fin n) :
    Desk.trim B i.val = cx i := by
  rw [Desk.trim,e.rise,e.term,e.cost]
  rfl

theorem Exact.crop_eq (e : Exact R x color h K B) (a : Panel rx K D.B)
    (q : color h = true) (r : ¬ InCore R h i) :
    crop B i.val = bx h i := by
  rw [crop,e.chief,e.cost,e.cost,e.body h _ q,← a h i (Ne.symm r),trim_at]
  rfl

theorem Exact.witness_eq (e : Exact R x color h K B) (a : Panel rx K D.B)
    (q : color h = true) (r : Wedge.home R h = h)
    (m : Outer rx color h i j) (d₀ : k = i ∨ k = j) :
    witness B (index B) k.val = true ↔ Petal.slope cx (bx h) i j ≠ 0 := by
  have y := underlying x m
  have l := e.partner y d₀
  have z : R.ofAxis k = R.ofAxis i := by rcases d₀ with rfl|rfl; rfl; exact y.right
  have g : aside B (index B) k.val = true := (e.outer r).mpr
    ⟨fun t u => Outer.white y t (u.trans z),fun u => y.other (z.symm.trans u)⟩
  have u : ¬ InCore R h j := fun c => y.other (y.right.symm.trans c)
  rw [witness,g,Bool.true_and,decide_eq_true_eq]
  change Petal.slope _ _ _ (Desk.mate B _) ≠ _ ↔ _
  rw [l.2,l.1,Petal.slope,Petal.slope,e.term_eq,e.term_eq,e.crop_eq a q y.other,e.crop_eq a q u]

theorem Exact.locate (e : Exact R x color h K B) (a : Panel rx K D.B)
    (c : Exterior rx color h) (r : Wedge.home R h = h) (f : Handle rx color h σ) :
    ∃ τ, Handle rx color h τ ∧ Matches τ (Desk.route B (index B)) := by
  cases f with
  | direct y =>
    have v : cx h ≠ 0 := y
    exact ⟨none,.direct y,by simp [Matches,Desk.route,e.chief,e.term_eq,v]⟩
  | through i j m q y t =>
    have u : cx h = 0 := y
    have v := (e.witness_eq a q r m (Or.inl rfl)).mpr t
    have v' := (largest_spec (witness B (index B)) (fun _ => 0) (size B) i.val (i.isLt.trans_eq e.width.symm) v).1
    let k := search B (index B)
    have d : k < size B := (largest_bound (witness B (index B)) (fun _ => 0) (size B)).elim id
      (fun l => l.trans_lt (Nat.zero_lt_of_lt (i.isLt.trans_eq e.width.symm)))
    let l : Fin n := ⟨k,d.trans_eq e.width⟩
    have w : witness B (index B) l.val = true := v'
    have b : aside B (index B) l.val = true := (Bool.and_eq_true _ _).mp w |>.1
    obtain ⟨s,o⟩ := (e.outer r).mp b
    obtain ⟨i',j',z,g⟩ := c l o s
    have h' := (e.witness_eq a q r z g).mp w
    have p := e.partner (underlying x z) g
    refine ⟨_,.through _ _ z q y h',?_,?_⟩
    · simp [Desk.route,e.chief,e.term_eq,u]
    intro f g e
    cases e
    exact Prod.ext p.1 p.2

end Desk
end NR15.Chamber

