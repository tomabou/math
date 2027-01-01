import FastLDMI.Global.Concrete.Lists
import FastLDMI.Global.Concrete.Settings

/-! # Every runtime setting is determined by individual integer literals -/

namespace FastLDMI.Global.Concrete.Listing
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 240000


abbrev Duo := Block × Block
abbrev Bundle := ℕ × Package × List Duo
abbrev Variant := ℕ × Bundle × List Duo
abbrev Family := Variant × Bundle × Block

/-- Built from finite lists, products and scalar literals exclusively. -/
abbrev Text := ℕ × ℕ × Package × Directory × Family × Package

def duo (p : Curve.PairSeed) : Duo := (block p.columns,block p.pointers)

theorem duo_unique : Function.Injective duo := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  simp only [duo,Prod.mk.injEq] at e
  rw [block_unique e.1,block_unique e.2]

def bundle (w : Format.Kit) : Bundle :=
  (w.depth,package w.kernels,array duo w.menu)

theorem bundle_unique : Function.Injective bundle := by
  rintro ⟨n,h,g,f⟩ ⟨n',h',g',f'⟩ e
  simp only [bundle,Prod.mk.injEq] at e
  obtain ⟨rfl,u,v⟩ := e
  rw [package_unique u,array_unique duo_unique v]

def variant (w : Wide.Blueprint) : Variant :=
  (w.steps,bundle w.kit,array duo w.menu)

theorem variant_unique : Function.Injective variant := by
  rintro ⟨n,h,k,hk,f⟩ ⟨n',h',k',hk',f'⟩ e
  simp only [variant,Prod.mk.injEq] at e
  obtain ⟨rfl,u,v⟩ := e
  cases bundle_unique u
  rw [array_unique duo_unique v]

def family (s : Regular) : Family := (variant s.wide,bundle s.kit,block s.seed)

theorem family_unique : Function.Injective family := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
  simp only [family,Prod.mk.injEq] at e
  obtain ⟨u,v,w⟩ := e
  rw [variant_unique u,bundle_unique v,block_unique w]

def parameters (p : Parameters) : Text :=
  (p.degree,p.threshold,package p.kernels,directory p.menu,family p.ordinary,package p.tied)

theorem parameters_unique : Function.Injective parameters := by
  rintro ⟨a,b,x,y,z,w⟩ ⟨a',b',x',y',z',w'⟩ e
  simp only [parameters,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,u,v,h,i⟩ := e
  rw [package_unique u,directory_unique v,family_unique h,package_unique i]

variable {ω : BandInput.Swift.Reader} {p : TS2.Plant.Code} {v : p.Valid}

/-- For fixed search implementations, these literal lists determine the
full procedure. Constructing the lists is a description of compile-time
data. No invocation needs to enumerate or deserialize the listing. -/
def literal : Settings ω p v ↪ Text :=
  ⟨fun s => parameters s.val,fun _ _ h => Subtype.ext (parameters_unique h)⟩

theorem fixed {s t : Settings ω p v} (h : literal s = literal t) :
    compiled s = compiled t :=
  congrArg compiled (literal.injective h)

end
end FastLDMI.Global.Concrete.Listing
