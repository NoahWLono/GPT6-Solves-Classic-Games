import DoubleSix.StakeDual

/-! A symmetric game witnessing the obstruction in the two-copy
comparison. The parameters are rational whenever the tilt is rational.
This is an auxiliary stochastic game, not a checker position. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split
noncomputable section

def p (r : ℝ) := (r-beta r)/(1+r)
def w (r : ℝ) := (alpha r+2*beta r)/(6+2*beta r)

structure Odds (r : ℝ) : Prop where
  simple : 1/8 ≤ p r
  reverse : 1/8 ≤ 1-p r
  triple : 1/8 ≤ w r
  stop : w r ≤ 1
  first : p r-r*(1-p r) = -beta r
  second : 1-p r-r*p r = alpha r/2
  risk : -beta r/2 ≤ -3*r*w r+(1-w r)*alpha r
  safe : 3*w r-(1-w r)*beta r = alpha r/2

theorem odds {r : ℝ} (h : Low r) : Odds r := by
  have a : 0 < 1+r := by linarith only [h.bot]
  have b : 0 < 6+2*beta r := by linarith only [h.prices.1]
  have u : p r*(1+r) = r-beta r := div_mul_cancel₀ _ a.ne'
  have v : w r*(6+2*beta r) = alpha r+2*beta r := div_mul_cancel₀ _ b.ne'
  have g := h.gap
  unfold disc at g
  constructor
  · apply le_of_mul_le_mul_right _ a
    unfold beta at *
    linarith only [h.bot,u]
  · apply le_of_mul_le_mul_right _ a
    unfold beta at *
    linarith only [h.top,u]
  · apply le_of_mul_le_mul_right _ b
    unfold beta alpha at *
    linarith only [h.top,v]
  · apply le_of_mul_le_mul_right _ b
    linarith only [h.prices.2.2,v]
  · linarith only [u]
  · unfold alpha beta at *
    linarith only [u]
  · apply le_of_mul_le_mul_right _ b
    have z := congrArg (fun y => (3*r+alpha r)*y) v
    dsimp only at z
    unfold alpha beta at *
    linarith only [z,g]
  linarith only [v]

inductive Seat
| aa | ab | ac | bb | ba | bc
deriving DecidableEq, Repr

namespace Seat
/-- The first letter identifies the roller and the second the owner
(c is centered). Change roller without changing the cube. -/
def flip : Seat → Seat
| aa => ba
| ab => bb
| ac => bc
| bb => ab
| ba => aa
| bc => ac

def roller : Seat → Bool
| aa | ab | ac => false
| bb | ba | bc => true

def canA : Seat → Bool
| aa | ac => true
| _ => false

def canB : Seat → Bool
| bb | bc => true
| _ => false
end Seat

open Seat
def S (r : ℝ) : Seat → ℝ
| aa | ac => alpha r
| ab => alpha r/2
| bb | bc => -beta r
| ba => -beta r/2

def T (r : ℝ) : Seat → ℝ
| aa => -beta r/2
| ab | ac => -beta r
| bb | ba | bc => alpha r/2

def D (r : ℝ) : Seat → ℝ := fun q => S r q.flip

#print axioms odds
end
end DoubleSix.Toy
