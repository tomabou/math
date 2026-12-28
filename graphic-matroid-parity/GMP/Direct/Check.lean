import GMP.Direct.Choose

/-! # Paying only for branches taken by the two-channel procedure -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

open GMP.Near.Fixed
variable {e f : h.Badge} {u₁ u₂ : Plugs.Units} {q : Delta.Room W} {row : Row n m}
variable {C : Colors.Catalog D.directory (numRows n m)} {st : Fields V} {find : Finder V}
variable {b : Bool} {amount : ℕ}
variable {step : Small V} {plain : Finder V} {t : ℕ}

structure Account (V : Type) where
  valid : V → Prop
  credit : V → ℕ

def Account.Paid (ctx : Account V) {N : ℕ} (p : ℕ)
    (P : Fin N → Prop) (z : V) (x : Run (V × ℕ)) :=
  ctx.valid x.1.1 ∧ Found P x.1.2 ∧ x.2 + ctx.credit x.1.1 ≤ ctx.credit z + p

variable {ctx : Account V}

noncomputable def request (B : h.Bag) (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) :=
  (keys (B.view true).virtual r y,B.purpose r y sel,ban)

def StepLaw (ctx : Account V) (step : Small V) (B : h.Bag) (u : Front (Row n m))
    (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) (p : ℕ) :=
  ∀ b, (B.filterAt r y sel b).1 = true → ∀ z, ctx.valid z →
    ctx.Paid p (OnSide B u r y sel ban b) z
      (step.run (z,h.rank r-1,b,B.filterAt r y sel b,ban))

def OrdinaryLaw (ctx : Account V) (plain : Finder V) (B : h.Bag) (u : Front (Row n m))
    (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) (t : ℕ) :=
  (B.filterAt r y sel false).1 = false → ∀ z, ctx.valid z →
    ctx.Paid t (OnSide B u r y sel ban false) z (plain.run (z,request B r y sel ban))

theorem resumed (h₁ : StepLaw ctx step B u r y sel ban p)
    (h₂ : OrdinaryLaw ctx plain B u r y sel ban t)
    (ok : ctx.valid z) {j : ℕ} (first : Found (OnSide B u r y sel ban true) j) :
    ctx.Paid (p+t+3) (Hit B u r y sel ban) z
      (resume step plain ((B.inquiry true r y sel ban,optionsAt B r y sel),z,j)) := by
  by_cases done : j = 0
  · subst j
    cases ep : (B.filterAt r y sel false).1
    · obtain ⟨live,found,paid⟩ := h₂ ep z ok
      change _ + _ ≤ _ at paid
      simp only [Account.Paid,resume,branch,Cost.eq,ret,optionsAt,ep,Bool.false_eq_true,
        ite_false,decide_true,ite_true]
      refine ⟨live,first.both found,?_⟩
      change 1+(0+(plain.run (z,request B r y sel ban)).2+1)+1 +
        ctx.credit (plain.run (z,request B r y sel ban)).1.1 ≤ _
      omega
    obtain ⟨live,found,paid⟩ := h₁ false ep z ok
    simp only [Account.Paid,resume,branch,Cost.eq,ret,optionsAt,ep,decide_true,ite_true]
    refine ⟨live,first.both found,?_⟩
    change 1+(0+(step.run (z,h.rank r-1,false,B.filterAt r y sel false,ban)).2+1)+1 +
      ctx.credit (step.run (z,h.rank r-1,false,B.filterAt r y sel false,ban)).1.1 ≤ _
    omega
  simp only [Account.Paid,resume,branch,Cost.eq,ret,decide_eq_true_eq,done,ite_false]
  exact ⟨ok,first.early done,by omega⟩

end GMP.Direct
