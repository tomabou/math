import GMP.Direct.Solved
import GMP.Hues.Private
import GMP.Hues.Reference

/-! # The step lists, the logical palette and their common potential -/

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
variable {step : Small V} {plain : Finder V}
variable {ctx : Account V}
open GMP.Hues.Private (Roster Desk)
variable {v₁ : Front (Row n m)} {a₀ : Desk} {scope : Console.Focus V Desk}
  {g : Hues.State} {roster : Roster}

structure Listed (h : FrozenChart G s t k a) (u : Front (Row n m)) (a₀ : Desk) : Prop where
  roster : Hues.Private.valid h u a₀.1
  color : Hues.Valid u a₀.2

noncomputable def bank (u : Front (Row n m)) (a₀ : Desk) :=
  Hues.Private.bank a₀.1 + Hues.bank u a₀.2

theorem agrees (msg : B.Inquiry true u r y sel ban) (step : (B.filterAt r y sel b).1 = true) :
    Hues.Private.Hit h u (h.rank r-1,b,B.filterAt r y sel b,ban) i ↔
      OnSide B u r y sel ban b i := by
  constructor
  · rintro ⟨live,grade,side,ok,hit⟩
    have p := (Hues.Private.permission u ban i).mpr ⟨live,ok⟩
    have eq : h.rank r = h.rank i + 1 := by
      change h.rank i = h.rank r - 1 at grade
      have := msg.high
      omega
    exact ⟨⟨p,fun no => hit ((msg.private_hit p eq side step).symm.trans no)⟩,side⟩
  rintro ⟨⟨valid,nz⟩,side⟩
  have lvl := msg.next_level nz
  exact ⟨valid.1,show h.rank i = h.rank r - 1 by omega,side,
    ((Hues.Private.permission u ban i).mp valid).2,
    fun no => nz ((msg.private_hit valid lvl side step).trans no)⟩

noncomputable def palette (h : FrozenChart G s t k a) (u : Front (Row n m)) : Account Desk :=
  ⟨Listed h u,bank u⟩

def query : Small Desk := ⟨Hues.Private.probe,Hues.Private.probe_checked⟩

theorem stepLaw (msg : B.Inquiry true u r y sel ban) :
    StepLaw (palette h u) query B u r y sel ban Hues.Private.price := by
  intro b eq z ok
  change Listed h u z at ok
  obtain ⟨live,colors,hit,bill⟩ :=
    Hues.Private.probe_constant ok.roster ok.color (h.rank r-1,b,B.filterAt r y sel b,ban)
  have agree := fun i => agrees (i:=i) msg eq
  refine ⟨⟨live,colors.symm ▸ ok.color⟩,?_,?_⟩
  · rcases hit with ⟨e,no⟩|⟨i,yes,e⟩
    · exact .inl ⟨e,fun i a => no i ((agree i).mpr a)⟩
    exact .inr ⟨i,(agree i).mp yes,e⟩
  dsimp only [palette,query,bank]
  rw [colors]
  simp only [Prod.mk.eta] at bill
  omega

def logical (z : Desk × ℕ) : Run (Desk × ℕ) :=
  Cost.bind (Registry.probe (z.1.2,z.2)) fun t => ret (z.1,t.2.1)

def tint : Posts.Local Desk ℕ ℕ := ⟨logical,by
  unfold logical
  certify_cost [Registry.probe_expr]⟩

theorem Listed.tint (ok : Listed h u a₀) (i : Row n m) :
    Reads Direct.tint a₀ i.val (u.tint i).val 5 := by
  obtain ⟨_,id,cost⟩ := ok.color.probe i
  simp only [Reads,Direct.tint,logical,Cost.bind,id,cost,ret]
  exact ⟨True.intro,le_rfl⟩

end GMP.Direct
