module
import Lean
-- Project modules
import all Papers.Paper02.Applications.Chromatic
import all Papers.Paper02.Applications.Clique
import all Papers.Paper02.Applications.ColoredThreshold
import all Papers.Paper02.Applications.Copies
import all Papers.Paper02.Applications.DegreeRange
import all Papers.Paper02.Applications.FractionalNumber
import all Papers.Paper02.Applications.LogRatio
import all Papers.Paper02.Applications.RealForm
import all Papers.Paper02.Applications.Threshold
import all Papers.Paper02.Applications.Uncolored
import all Papers.Paper02.Balance
import all Papers.Paper02.Calendar
import all Papers.Paper02.Cells
import all Papers.Paper02.ClosingBounds
import all Papers.Paper02.Commitments
import all Papers.Paper02.Conflicts
import all Papers.Paper02.Coupled
import all Papers.Paper02.Deviation
import all Papers.Paper02.Discount
import all Papers.Paper02.DiscountDrift
import all Papers.Paper02.Finish
import all Papers.Paper02.FourCycle
import all Papers.Paper02.Fourth
import all Papers.Paper02.FourthDrift
import all Papers.Paper02.Fractional
import all Papers.Paper02.GraphSetting
import all Papers.Paper02.LineLocal
import all Papers.Paper02.LineLoss
import all Papers.Paper02.LineSums
import all Papers.Paper02.Lines
import all Papers.Paper02.LocalBudget
import all Papers.Paper02.LocalCosts
import all Papers.Paper02.LocalPacking
import all Papers.Paper02.LocalRound
import all Papers.Paper02.LocalScale
import all Papers.Paper02.Main
import all Papers.Paper02.Masks
import all Papers.Paper02.MeasuredDeviation
import all Papers.Paper02.Notices
import all Papers.Paper02.ObservedRound
import all Papers.Paper02.Outcome
import all Papers.Paper02.OutcomeLemma
import all Papers.Paper02.OuterScore
import all Papers.Paper02.Overlaps
import all Papers.Paper02.PartialState
import all Papers.Paper02.Placement
import all Papers.Paper02.Polynomial
import all Papers.Paper02.ProposalCount
import all Papers.Paper02.Reductions
import all Papers.Paper02.Regime
import all Papers.Paper02.Rescale
import all Papers.Paper02.ReserveStep
import all Papers.Paper02.Results
import all Papers.Paper02.Rotation
import all Papers.Paper02.RotationMatrix
import all Papers.Paper02.RoundData
import all Papers.Paper02.RoundMeans
import all Papers.Paper02.Scale
import all Papers.Paper02.Score
import all Papers.Paper02.ScoreTransfer
import all Papers.Paper02.Shared.Activation
import all Papers.Paper02.Shared.Asymmetric
import all Papers.Paper02.Shared.Averages
import all Papers.Paper02.Shared.Capacity
import all Papers.Paper02.Shared.Decoupling
import all Papers.Paper02.Shared.Deviation
import all Papers.Paper02.Shared.Experiment
import all Papers.Paper02.Shared.LocalChange
import all Papers.Paper02.Shared.Matrix
import all Papers.Paper02.Shared.MeasuredChange
import all Papers.Paper02.Shared.ObservedTrials
import all Papers.Paper02.Shared.ProductLaw
import all Papers.Paper02.Shared.WithoutReplacement
import all Papers.Paper02.Sharp.Bins
import all Papers.Paper02.Sharp.Charge
import all Papers.Paper02.Sharp.Completion
import all Papers.Paper02.Sharp.Construction
import all Papers.Paper02.Sharp.Dense
import all Papers.Paper02.Sharp.Design
import all Papers.Paper02.Sharp.Entropy
import all Papers.Paper02.Sharp.Grid
import all Papers.Paper02.Sharp.RandomBins
import all Papers.Paper02.Sharp.Rounding
import all Papers.Paper02.Sharp.Rules
import all Papers.Paper02.Sharp.Sizes
import all Papers.Paper02.Silence
import all Papers.Paper02.Spread
import all Papers.Paper02.Stages
import all Papers.Paper02.Statements
import all Papers.Paper02.Survival
import all Papers.Paper02.SurvivalBounds
import all Papers.Paper02.SurvivalRound
import all Papers.Paper02.Tariff
import all Papers.Paper02.Tests
import all Papers.Paper02.Transition
import all Papers.Paper02.TrialIndex
import all Papers.Paper02.TrialMass
import all Papers.Paper02.TrialOrder
import all Papers.Paper02.UniformErrors
import all Papers.Paper02.Walks
import all Papers.Paper02.WeightChange
import all Papers.Shared.Analysis.CoinExponential
import all Papers.Shared.Analysis.MomentExponent
import all Papers.Shared.Combinatorics.ListedBijection
import all Papers.Shared.GraphTheory.Packing
import all Papers.Shared.GraphTheory.SauerSpencer
import all Papers.Shared.Probability.CoinAverage
import all Papers.Shared.Probability.CoinCondition
import all Papers.Shared.Probability.CoinLaw
import all Papers.Shared.Probability.CoinMGF
import all Papers.Shared.Probability.CoinReveal
import all Papers.Shared.Probability.CoinTail
import all Papers.Shared.Probability.ConditionalMarginals
import all Papers.Shared.Probability.ConditionalMeans
import all Papers.Shared.Probability.ConditionalMoments
import all Papers.Shared.Probability.CoordinateScope
import all Papers.Shared.Probability.DrawCoordinates
import all Papers.Shared.Probability.EventAvoidance
import all Papers.Shared.Probability.ExposeValue
import all Papers.Shared.Probability.FiniteConditioning
import all Papers.Shared.Probability.FiniteFrequency
import all Papers.Shared.Probability.FiniteLaw
import all Papers.Shared.Probability.FiniteSimplex
import all Papers.Shared.Probability.IndependentResources
import all Papers.Shared.Probability.LawCharge
import all Papers.Shared.Probability.LawCondition
import all Papers.Shared.Probability.LawMixture
import all Papers.Shared.Probability.LocalStatistics
import all Papers.Shared.Probability.LopsidedApplications
import all Papers.Shared.Probability.LopsidedLocalLemma
import all Papers.Shared.Probability.MomentTail
import all Papers.Shared.Probability.OrderedDraw
import all Papers.Shared.Probability.PermutationPrescription
import all Papers.Shared.Probability.PrescriptionSwap
import all Papers.Shared.Probability.ResidualBijection
import all Papers.Shared.Probability.ResourceGraph
import all Papers.Shared.Probability.UniformBijections
import all Papers.Shared.Probability.UniformCoordinates
import all Papers.Shared.Probability.WeightedPermutation
-- End project modules

/- Use the environment's module table to include generated declarations and
private helpers, irrespective of the declaration's namespace. -/
open Lean

def localUses (env : Environment) (e : Expr) : String := Id.run do
  let mut uses := #[]
  for n in e.getUsedConstants do
    if let some idx := env.getModuleIdxFor? n then
      if (`Papers).isPrefixOf env.header.moduleNames[idx.toNat]! then
        uses := uses.push n.toString
    else if (`Papers).isPrefixOf n || n.toString.startsWith "_private.Papers." then
      uses := uses.push ("UNKNOWN." ++ n.toString)
  return String.intercalate " " uses.toList

def unitCensus (env : Environment) : Elab.Command.CommandElabM Unit := do
  for m in env.header.moduleNames do
    if (`Papers).isPrefixOf m then
      let some idx := env.getModuleIdx? m | throwError "Missing {m}"
      IO.println s!"MODULE|{m}"
      for c in env.header.moduleData[idx.toNat]!.constants do
        let n := c.name
        if c.isAxiom || c.isUnsafe then throwError "Unexpected declaration {n}"
        let val := c.value? (allowOpaque := true)
        if c.isTheorem && val.isNone then throwError "No theorem body for {n}"
        -- An equation lemma can be materialized in two downstream importers.
        -- Only merge it after comparing the actual kernel type and proof term.
        if env.getModuleIdxFor? n != some idx then
          let some other := env.find? n | throwError "Missing original {n}"
          unless c.isTheorem && c.type == other.type && val == other.value? (allowOpaque := true) do
            throwError "Conflicting declarations {n} in {m}"
          IO.println s!"DUPLICATE|{m}|{n}"
          continue
        let kind := if !c.isTheorem then "decl"
          else if env.isProjectionFn n then "field"
          else if n.isInternal || isPrivateName n then "aux"
          else "proof"
        let deps := localUses env c.type
        let uses := (val.map (localUses env)).getD ""
        IO.println s!"ITEM|{m}|{n}|{kind}|{deps}|{uses}"

def closedClaim (env : Environment) (n : Name) (ps : List Name) :
    Elab.Command.CommandElabM Unit := do
  let some (.thmInfo info) := env.find? n | throwError "Not a theorem {n}"
  let spec := (ps.map mkConst').reverse
  let p :: rest := spec | throwError "Empty claim {n}"
  let expected := rest.foldl (fun r l => mkApp2 (mkConst ``And) l r) p
  unless info.type == expected do throwError "Unexpected type of {n}: {info.type}"
  IO.println s!"CLOSED|{n}"
where mkConst' (p : Name) := mkConst p

open Papers.Paper02 in
run_cmd do
  let env ← getEnv
  unitCensus env
  let claims := [(``theorem12, ``Theorem12), (``mainPartI, ``MainPartI),
    (``mainPartII, ``MainPartII), (``theorem13, ``Theorem13),
    (``theorem14, ``Theorem14), (``theorem71, ``Theorem71),
    (``lemma31, ``Lemma31), (``lemma32, ``Lemma32), (``lemma33, ``Lemma33),
    (``lemma41, ``Lemma41), (``lemma51, ``Lemma51)]
  for (n, v) in claims do closedClaim env n [v]
  let main := [``Theorem12, ``Theorem13, ``Theorem14, ``Theorem71]
  closedClaim env ``all_theorems main
  closedClaim env ``all_results (main ++ [``Lemma31, ``Lemma32, ``Lemma33, ``Lemma41, ``Lemma51])
