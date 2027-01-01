import WLMI.Language.InterpretTree

/-!
# A resource invariant for rational executions of the untyped syntax

`Ext s t u` records that after at most `t` ticks we may use state `u`
instead of `s`. Static bounds cover the natural parameters of the tree.
The only dynamic side condition is `Safe` at executed instructions.
-/

namespace WLMI.History
open Twin

abbrev V := Value ℚ

structure Policy (σ : Type) where
  Good : σ → V → Prop
  Ext : σ → ℕ → σ → Prop
  Static : ℕ → Prop
  Safe : Instruction → V → Prop
  refl : ∀ s, Ext s 0 s
  trans : ∀ {s t u m n}, Ext s m t → Ext t n u → Ext s (m+n) u
  more : ∀ {s t n m}, Ext s n t → n ≤ m → Ext s m t
  mono : ∀ {s t n x}, Ext s n t → Good s x → Good t x
  nat : ∀ {s n i}, Static n → i < n → Good s (.nat i)
  prod : ∀ {s x y}, Good s x → Good s y → Good s (.prod x y)
  fst : ∀ {s x}, Good s x → Good s x.fst
  snd : ∀ {s x}, Good s x → Good s x.snd
  inl : ∀ {s x y}, Good s x → x.out = .inl y → Good s y
  inr : ∀ {s x y}, Good s x → x.out = .inr y → Good s y
  some : ∀ {s x y}, Good s x → x.maybe = Option.some y → Good s y
  empty : ∀ {s}, Good s .empty
  full : ∀ {s x}, Good s x → Good s (.full x)
  items : ∀ {s x}, Good s x → ∀ y ∈ x.items, Good s y
  stack : ∀ {s xs}, (∀ y ∈ xs, Good s y) → Good s (.stack xs)
  array : ∀ {s n} {f : Fin n → V}, (∀ i, Good s (f i)) → Good s (.array f)
  step : ∀ {s op x}, Good s x → Safe op x → ∃ t, Ext s 1 t ∧ Good t (op.apply x)

end WLMI.History
