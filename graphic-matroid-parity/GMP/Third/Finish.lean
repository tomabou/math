import GMP.Third.Registry
import GMP.Third.Launch
import GMP.Charge.Settled

/-! # Integration of the three-name search with the parity driver -/

namespace GMP.Third


open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

open GMP.Shell.Meta
variable {b cap fee : ℕ} {K : Press.Kit W} {ℓ : Tracks.Ledger G}

open FrozenChart
variable {F : Thick.Device W Tour.History.Data} {cpu : Vault.Service F} {T : h.Itinerary}
  {r j d₀ a₀ : ℕ}


open Press

theorem issue {price : ℝ}
    (read : Shelf.WordLaw prep ask c)
    (works : Thick.Works F ask c Tour.History.current rankBudget 2)
    (law : SheetCost b W) (service : Indexed q) (funds : Funding c r)
    (degree : Charge.Degree cpu.engine.sys F (Vault.charge F) j)
    (key : Charge.Large (initial q c+Press.rate b q c+4*r) c d₀ a₀ j price) :
    Shelf.Declared (f := cpu.engine.sys) .third (cpu.dispatch (Vault.writer cpu.total ask))
      (Vault.declare prep cpu.total) Tracks.blank ask cpu.contact none c d₀ a₀ j (87*price) := by
  intro n m k G s t a sh pos hs range h line named L lib w v U cert stored
  obtain ⟨M,y,start,zero,point,book,stock,first,extra,paid⟩ :=
    launch (cmd := Shelf.policy n k) cpu works law service read funds sh pos line named lib cert
      stored (Charge.square sh range) rfl rfl
  let d := Charge.access F n m d₀
  refine ⟨(M.batch cpu).plan,(M.stage cpu h.emptyBag y).site,Station.registry cpu start,d,first,
    Station.matches_start cpu start,Nat.le_add_right _ _,?_,Station.offers cpu start,?_⟩
  · have probe := Station.probe cpu start w (Nat.le_add_left _ (d₀*batchWidth n m))
    rw [book,stock,point] at probe
    exact probe
  have inv := Charge.third degree sh range key (M.batch cpu) (M.stage cpu h.emptyBag y)
    rfl extra zero paid
  have := M.balance cpu
  exact inv.stack (by omega)

def Provides : Prop :=
  ∀ {W : Type} (ask : Shelf.Get W) (c : ℕ), ∃ F : Thick.Device W Tour.History.Data,
    Thick.Works F ask c Tour.History.current rankBudget 2 ∧ Thick.Total F F.cost ∧ Thick.Signed F

theorem program (supply : Provides) : Shelf.Conditional .third := by
  obtain ⟨W,prep,ask,c,read⟩ := Shelf.word_engine
  obtain ⟨F,works,total,sgn⟩ := supply ask c
  obtain ⟨cpu⟩ := Vault.service total sgn
  obtain ⟨b,law⟩ := sheet_cost W
  obtain ⟨q,service⟩ := Press.indexed
  obtain ⟨r,funds⟩ := funding c
  obtain ⟨j,pay⟩ := Charge.degree cpu.engine.sys F (Vault.priced F)
  apply Shelf.declaration (D := cpu.dispatch (Vault.writer cpu.total ask))
    (declare := Vault.declare prep cpu.total) (A := cpu.contact) (τ := none)
    (f := cpu.engine.sys) (r := Tracks.blank) Tracks.badge_scalar read
  intro d₀ a₀
  obtain ⟨K,nn,key⟩ := Charge.large (initial q c+Press.rate b q c+4*r) c d₀ a₀ j
  exact ⟨j,87*K,by positivity,issue (cpu := cpu) read works law service funds pay key⟩

end GMP.Third
