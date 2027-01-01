import FastLDMI.Blocking.Pipe.Wide.Main
import FastLDMI.Global.Spiral.Templates

/-! # One ordinary search template for every dimension and field -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Concrete
open Finder Blocking.Tree
noncomputable section

set_option synthInstance.maxSize 2200

open Blocking.Tree.Tier

/-- The two branches use fixed finite multiplication schemes. -/
structure Regular where
  wide : Wide.Blueprint
  kit : Format.Kit
  seed : MM.Seed

def Regular.catalog (r : Regular) (ω : BandInput.Swift.Reader) : Compressed.Catalog :=
  Wide.Combined.combine Wide.Combined.tested (Wide.Mounted.catalog ω r.wide)
    (Epoch.Mounted.catalog r.kit r.seed)

def Ordinary (ω : BandInput.Swift.Reader) (p : Compressed.Catalog) : Prop :=
  ∃ r : Regular, p = r.catalog ω

theorem ordinary {ω : BandInput.Swift.Reader} (sw : BandInput.Swift.Available ω) :
    Compressed.Supplies (Ordinary ω) := by
  intro ε h
  obtain ⟨_,v⟩ := Format.fine h
  obtain ⟨y,C,L,e,a⟩ := Wide.Blueprint.exists_valid v.1
  have z : Wide.Mounted.Uniform (Wide.Mounted.catalog ω y) (y.constant C L ε) ε :=
    ⟨Epoch.Schedule.positive ..,Wide.Mounted.det sw y,by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact Wide.Mounted.served sw h y (Wide.Blueprint.fine_from h v e) a tt ll live⟩
  obtain ⟨k,E,D,F,i,b⟩ := Epoch.Schedule.obtain_supply v.1
  have u : Epoch.Mounted.Uniform (Epoch.Mounted.catalog k E)
      (Epoch.Schedule.constant k.depth D F ε) ε :=
    ⟨Epoch.Schedule.positive ..,Epoch.Mounted.det k E,by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact Epoch.Mounted.served h k E (i.symm ▸ v) b tt ll live⟩
  exact ⟨_,_,⟨⟨y,k,E⟩,rfl⟩,Wide.Combined.join z u h Wide.Combined.tested⟩

end
end FastLDMI.Global.Concrete
