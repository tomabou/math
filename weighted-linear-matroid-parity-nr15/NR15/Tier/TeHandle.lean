import NR15.Tier.TeHot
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
local notation "M" => TickMatrix w
local notation "d" => elapsed x


theorem Fire.alone (u : Fire w color h) (y : Outer rx color h i j)
    (a : w.guide.point i ≠ h) : ∃ m, Two w i j m := by
  have v : Petal.Solo w.guide i := u.core.solo i (by rw [u.pin];exact a)
  have t : Twin R i j := ⟨y.left,y.right,y.diff,y.only⟩
  by_cases b : w.res.full (R.ofAxis i)
  · exact ⟨_,t,v,.heat b⟩
  by_cases l : w.res.dark (R.ofAxis i)
  · exact ⟨_,t,v,.cold l⟩
  exact ⟨_,t,v,.sink l b⟩

theorem Two.sum (v : Two w i j m) : py i + py j = px i + px j := by
  rw [peel_price w,Look.price,Guide.advance,Guide.advance,v.speeds.1,v.speeds.2]
  cases v.role <;> norm_num [first,last] <;> ring

theorem Two.keep (v : Two w i j m) (l : Tight n x) : Keeps (some (i,j)) M := by
  let a : State F := (0,(0,0),(0,0),winding (piles n x j))
  exact (v.link l (s:=a) rfl).keeps

theorem Two.outer (v : Two w i j m) (l : Tight n x) (u : Fire w color h)
    (a : w.guide.point i ≠ h) (b : Outer rx color h i j) : Outer ry color h i j :=
  ⟨v.firm l,b.fst,b.snd,mt u.joined.mp a⟩

theorem Fire.handle (u : Fire w color h) (q : Handle rx color h σ) (l : Tight n x) :
    Keeps σ M ∧ ∀ i j, σ = some (i,j) →
      Outer ry color h i j ∧ py i + py j = px i + px j := by
  cases q with
  | direct => exact ⟨trivial,by simp⟩
  | through i j a _ z b =>
    have e : w.guide.point i ≠ h := fun r =>
      (Handle.lit b).elim (fun t => t (u.core.quiet u.pin z r))
        (fun t => t (u.core.quiet u.pin z ((congrArg w.guide.pin a.right).trans r)))
    obtain ⟨m,v⟩ := u.alone a e
    refine ⟨v.keep l,?_⟩
    intro i₁ j₁ t;injection t with e;cases e
    exact ⟨v.outer l u e a,v.sum⟩

theorem Fire.shift (u : Fire w color h) (q : Handle rx color h σ) (l : Tight n x) :
    Shifted rx ry σ color h px py M d := by
  refine ⟨fun k => ?_,(u.handle q l).1,u.boss,u.wage,
    fun k a => u.lower (u.leader a.1) a.2.2,fun k a => ⟨_,u.axis (u.leader a.1)⟩⟩
  exact ⟨fun a => ⟨(u.black a.2.1).mp a.1,a.2⟩,fun a => ⟨(u.black a.2.1).mpr a.1,a.2⟩⟩

end NR15.Chamber
