import NR53.ExploreStep

/-! A bidirectional incidence list. Reading the occupancy bit of the source suffices for either orientation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Topology
open Finset Reel UMP.Shell UMP.Shell.TreeBasis UMP.Shell.TreeBasis.Planner
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

structure Plot (F : Type) [Field F] where
  W : Type
  R : Type
  [de : DecidableEq W]
  addr : W → ℕ
  inj : Function.Injective addr
  es : List (W × W)
  D : W → List R
  M : R → W → F
  support : HubCut.Supports M D
  live : Mem Bool
  active : ∀ x, live (addr x) = true ↔ D x ≠ []

attribute [instance] Plot.de

namespace Plot
variable (g : Plot F)

def scene : Scene := ⟨g.W,g.R,g.addr,g.inj,arcs g.D g.es⟩
def raw := (g.live,edges g.addr g.es)
def cost : ℝ := g.es.length + (1:ℝ)

def send (l : List (g.W × g.W)) :=
  g.scene.raw (l.filterMap (fun p => (g.D p.1).head?.map
    (fun x => (⟨p.1,p.2,x⟩ : Pick g.W g.R))))

omit [DecidableEq F] in
theorem send_cons (p : g.W × g.W) (l : List (g.W × g.W)) :
    g.send (p::l) = if g.live (g.addr p.1) then push (edge g.addr p) (g.send l)
      else g.send l := by
  cases a : g.D p.1 with
  | nil => rw [ite_eq_right (fun b => (g.active _).mp b a)];simp [send,List.filterMap_cons,a];rfl
  | cons x xs =>
    rw [ite_eq_left ((g.active _).mpr (by rw [a];simp))]
    simp [send,a,Scene.raw,image_cons,Scene.pair,edge,scene]

omit [DecidableEq F] in
theorem low : Budget (cost (F := F)) := fun i => by simp [cost]
omit [DecidableEq F] in
theorem base : (g.es.length:ℝ) ≤ g.cost := by simp [cost]

theorem paid_swap : Paid F (raw (F := F))
    (fun i => edges i.addr (i.es.map Prod.swap)) cost := by
  apply linear (l := fun i : Plot F => i.es) (f := fun i => edge i.addr)
    (d := fun _ => clear) (r := fun i l => edges i.addr (l.map Prod.swap))
    low base Paid.input.snd
  · exact ((fixed_nil fixed_clear).paid _ low).congr (fun i => by simp [edges,clear])
  let z := NR53.Fixed.var (F := F) (X := (Mem Bool × Arcs) × Arc × Arcs)
  apply ((fixed_push (z.snd.fst.snd.pair z.snd.fst.fst) z.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  rw [List.map_cons,edges,image_cons]
  rfl

theorem paid_send (l : ∀ i : Plot F, List (i.W × i.W))
    (size : ∀ i, ((l i).length:ℝ) ≤ i.cost)
    (data : Paid F raw (fun i => edges i.addr (l i)) cost) :
    Paid F raw (fun i => i.send (l i)) cost := by
  apply linear (l := l) (f := fun i => edge i.addr)
    (d := fun _ => clear) (r := fun i => i.send) low size data
  · exact ((fixed_nil fixed_clear).paid _ low).congr
      (fun i => by simp [send,Scene.raw])
  let z := NR53.Fixed.var (F := F) (X := (Mem Bool × Arcs) × Arc × Arcs)
  apply (((z.fst.fst.get z.snd.fst.fst).branch
      (fixed_push z.snd.fst z.snd.snd) z.snd.snd).paid _ (fun _ => le_rfl)).congr
  intro j
  exact (send_cons _ _ _).symm

theorem paid_arcs :
    Paid F (raw (F := F)) (fun i => i.scene.raw i.scene.ps) cost := by
  have a := paid_send (F := F) (fun i => i.es) base Paid.input.snd
  have b := paid_send (F := F) (fun i => i.es.map Prod.swap)
    (by intro i;rw [List.length_map];exact base _) paid_swap
  apply ((a.pair b).seq (paid_concat _ _ low (by
    intro i;exact le_trans (Nat.cast_le.mpr (List.length_filterMap_le ..)) (base i)))).congr
  intro i
  simp only [send,Scene.raw,concat_eq,scene,arcs,List.filterMap_append]
end Plot

end NR53.Topology
