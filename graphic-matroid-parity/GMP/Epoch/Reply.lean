import GMP.Epoch.Prompt

/-! # One charged direction choice, preparation, and lookup -/

namespace GMP.Epoch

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
open GMP.Direct GMP.Near.Fixed 
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}
variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}
open GMP.Near.Engine (Prompt Batch)
open GMP.Near.Pure (Values)
open GMP.Panels.Dispatch (Request)
variable {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {H : Near.Short.Menu × Near.Short.Menu} {vals : Values} {q₁ : Near.Tier.Request}

def direction (z : Space F × Request) := issue (brief z)

theorem answer_eq (α : Duo (Space F)) (z : α.Active) (msg : Request) :
    let key := direction (z.2,msg)
    let state := putIssue (α:=α) z key.2
    let t := preparePrompt key.1 state.2
    let p := α.look key.1 (state,t.1)
    answer α (z,msg) = (p.1,(issueCode.run (brief (z.2,msg))).2+(t.2+p.2+1+1)+1) := by
  simp only [answer,Cost.bind,issueCode.value,branch,ret,direction,Nat.zero_add]
  cases eq : (issue (brief (z.2,msg))).1 <;> rfl

noncomputable def overhead (d : ℕ) := issueCode.bounded.choose+d+3

def Routed (_o : Stock α x₁ x₂) (B : h.Bag) (u : Front (Row n m)) (g : Row n m → Bool)
    (p : Page F) (H : Near.Short.Menu × Near.Short.Menu) (vals : Values)
    (e : Space F) (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) (d : ℕ) :=
  let key := direction (e,Direct.request B r y sel ban)
  let w := publish e key.2
  let t := preparePrompt key.1 w
  α.Offered x₁ x₂ (snap h u g p) H vals w key.1 t.1 (Near.Tier.wanted B u r y sel)
    (Near.Tier.target B u r y sel ban) ∧ t.2 ≤ d

private theorem charged {a b c d e f g j : ℕ}
    (fee : a ≤ b) (one : c ≤ d) (search : e+f ≤ g+j) :
    a+(c+e+1+1)+1+f ≤ g+(j+(b+d+3)) := by omega

attribute [local irreducible] preparePrompt issueCode issue Direct.request Duo.look

theorem Stock.Hot.reply (hot : o.Hot (snap h u g p) H vals st)
    (path : Routed o B u g p H vals st.2 r y sel ban d) :
    let y₀ := answer α (st,Direct.request B r y sel ban)
    o.Hot (snap h u g p) H vals y₀.1.1 ∧
    y₀.1.1.2.2.1 = st.2.2.1 ∧
    Direct.Found (Direct.OnSide B u r y sel ban false) y₀.1.2 ∧
    y₀.2 + o.credit vals y₀.1.1 ≤ o.credit vals st + (search α x₁ x₂ + overhead d) := by
  let msg := Direct.request B r y sel ban
  let key := direction (st.2,msg)
  have view : Valid h u g p st.2 := hot.valid
  have next := hot.update (Near.Bins.Changes.refl _) (view.publish key.2).mem
  obtain ⟨good,small⟩ := path
  obtain ⟨eq,after,win,bill⟩ := next.look good
  have same := congrArg (fun e : Space F => e.2.1) eq
  rw [answer_eq]
  exact ⟨after,same,found win,
    charged (issueCode.bounded.choose_spec _) small bill⟩

end GMP.Epoch
