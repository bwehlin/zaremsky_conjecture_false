#!/bin/sh
# Proof modules are beside this file; the statement and its definitions are one directory up. A pinned
# Mathlib 4.19 must be supplied and have the listed imports built.
set -eu
HERE="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
: "${MATHLIB_DIR:?set MATHLIB_DIR to a Mathlib v4.19.0 checkout}"
MATHLIB_DIR="$(cd -- "$MATHLIB_DIR" && pwd)"
build="${REPLAY_BUILD_DIR:-}"
if [ -n "$build" ]; then
  mkdir -p "$build"
  build="$(cd "$build" && pwd)"
else
  build="$(mktemp -d)"
  trap 'rm -rf "$build"' EXIT HUP INT TERM
fi
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
src() {
  if [ -f "$HERE/$1.lean" ]; then
    echo "$HERE/$1.lean"
  elif [ -f "$HERE/../$1.lean" ]; then
    echo "$HERE/../$1.lean"
  elif [ -f "$HERE/../fourier/$1.lean" ]; then
    echo "$HERE/../fourier/$1.lean"
  else
    echo "$HERE/../fourier_followup/$1.lean"
  fi
}
modules="ZaremskyCertificate ZaremskyFourier ZaremskyHighDenominators ZaremskyParityVariance ZaremskyMaskDistance \
ZaremskyHalfScalars ZaremskyHalfPairs ZaremskyDiagonalFour ZaremskyFlatRemoval ZaremskyContraction \
ZaremskyResidualSamples ZaremskyRecoveryRank ZaremskyHighFlatObstruction ZaremskySparseBaseline ZaremskyAffineBaseline \
ZaremskyRecoveryBlocks ZaremskyTypeRecovery ZaremskyAffineRecovery ZaremskyBinaryPacking ZaremskyRecoveryCandidate \
ZaremskyTailScalar ZaremskyTailProjection ZaremskyTailContainer ZaremskyBentCorrection ZaremskyDenominatorEleven \
ZaremskyQuadraticWalsh ZaremskyQuadraticPolar ZaremskyQuadraticMaskSpectrum ZaremskyMaskCorrection ZaremskyLargeBias \
ZaremskyMiddleBias ZaremskyExcludeEleven ZaremskyDenominatorTen ZaremskyCubicSlices ZaremskyQuadraticWeight \
ZaremskySliceSurplus ZaremskySliceEnlarge ZaremskyRankTwoPolar ZaremskyCubicPlane ZaremskyCubicTwoFlat \
ZaremskyCubicCoordinates ZaremskyWalshNorm ZaremskyNormBarrier ZaremskyTwoFlatObstruction ZaremskyCubicIndependent \
ZaremskyCubicComplete ZaremskyAffineFibers ZaremskyCubicFlatExclude ZaremskyCubicCaseExclude ZaremskyCarrierCorrection \
ZaremskyHyperplaneCarrier ZaremskyCarrierSpectrum ZaremskyCarrierRemainder ZaremskyExcludeTen ZaremskyTriangularDegree \
ZaremskyTopDerivatives ZaremskyCubicLeading ZaremskyCubicContractions ZaremskyCubicRestriction ZaremskyCubicUniqueness \
ZaremskyCubicDivisors ZaremskyCubicWeightGap ZaremskyQuarticSlices ZaremskyQuarticCoordinates ZaremskyQuadraticDivisors \
ZaremskyQuarticInterpolate ZaremskyQuarticTwoFlats ZaremskySmithDescent ZaremskySmithInvolution ZaremskySmithBasis \
ZaremskySimplicialComplex ZaremskySimplicialBoundary ZaremskyFlagSmith ZaremskyOrbitSmith ZaremskyBoxSmith ZaremskyFacePush \
ZaremskyFiniteSupportChains ZaremskyLatticeChains ZaremskyChainCone ZaremskyChainCarrier ZaremskyChainLift \
ZaremskySubdivisionChains ZaremskyIteratedContiguity ZaremskyRealization ZaremskyBarycentricMesh \
ZaremskyFiniteContraction ZaremskyWeakRealization ZaremskyGeometricCounterexample ZaremskyCubicNormalForm \
ZaremskyCubicClassification ZaremskyQuarticCaseExclude ZaremskyQuarticCarrier ZaremskyQuarticSpectrum \
ZaremskyQuarticRemainder ZaremskyQuarticEvenSupport ZaremskyQuarticEvenTest ZaremskyQuarticChart \
ZaremskyQuarticFlatCases ZaremskyQuarticQuadraticCase ZaremskyExcludeNine ZaremskyQuinticMask ZaremskyQuarticWeightGap \
ZaremskyLeadingForms ZaremskyVolumeForms ZaremskyQuinticSlices ZaremskyQuinticCoordinates \
ZaremskyShortTradeOrthogonality ZaremskyShortTradeParseval ZaremskyShortTradeFlat ZaremskyShortTradeMoments \
ZaremskyShortTradePivot ZaremskyShortTradeCube ZaremskyShortTradeRigidity ZaremskyTradeTypes ZaremskySixPlusNine \
ZaremskyRoundingScalars ZaremskyRoundingSixteen ZaremskyRoundedSpectrum ZaremskyWeightedBent ZaremskyWeightedBase \
ZaremskyQuadraticEnergy ZaremskyPolarCoordinates ZaremskyPolarPhase ZaremskyPolarPhysical ZaremskyStrongSquare \
ZaremskyStrongTailScalars ZaremskyStrongTail ZaremskyQuarticClassification ZaremskyCoveredScalars ZaremskyCoveredMoments \
ZaremskyQuarterArray ZaremskyCoveredGap ZaremskyQuarterSixBridge ZaremskyQuarterTrade ZaremskyQuarterSwap \
ZaremskyQuarterGram ZaremskyQuarterKernel ZaremskyQuarterBlocks ZaremskyQuarterBlockKernel ZaremskyQuarterClassification \
ZaremskyPhysicalSubsets ZaremskyQuarterSamples ZaremskyQuarterRigidity ZaremskyRemainingDenominators ZaremskySixteenMask \
ZaremskyQuinticFlatObstructions ZaremskyQuinticSelectors ZaremskyAffineSection ZaremskyQuinticHyperplane \
ZaremskyQuinticSpectrum ZaremskyQuinticRemainder ZaremskyQuinticEvenSupport ZaremskyBentCoset \
ZaremskyQuinticQuadraticCase ZaremskyQuinticCaseSplit ZaremskyVolumeContraction ZaremskyQuarticUniqueness \
ZaremskyQuinticDisjoint ZaremskyCubicRadicalBound ZaremskyQuinticExceptionalRank ZaremskyQuinticSupported \
ZaremskyExcludeEight ZaremskyIntermediateMasks ZaremskyGeneralSliceSurplus ZaremskyGeneralWeightGap \
ZaremskyGeneralMaskCoordinates ZaremskyPureTop ZaremskyVolumeRankOne ZaremskyGeneralVolumeUniqueness \
ZaremskyGeneralPlane ZaremskyStrictMaskClassification ZaremskyMaskChart ZaremskyMaskFlatExclusion ZaremskyMaskReduction \
ZaremskyGeneralCarrierSpectrum ZaremskyGeneralCarrierRemainder ZaremskyDisjointCorrection ZaremskyGeneralQuadraticCase \
ZaremskyExcludeSevenSix ZaremskyFullCarrierPeriod ZaremskyCarrierThirtyTwoFull ZaremskyBoundaryCorrection \
ZaremskyCarrierThirtyTwo ZaremskyThirtyTwoReduction ZaremskySixOutsideEdges ZaremskyOutsideDirections \
ZaremskyFlatOutsideRecovery ZaremskyFlatOutsideGraph ZaremskyFlatDirectionOccupancy ZaremskyFlatRankBound \
ZaremskyExcludeFive ZaremskyExtendedBoundaryCorrection ZaremskyHyperplaneCorrection ZaremskyCarrierSixteen \
ZaremskyExcludeFour ZaremskyEighthMask ZaremskyEighthLowShapes ZaremskyCubicOrthogonal ZaremskyOddProjection \
ZaremskyProjectionRanks ZaremskyPunctureFour ZaremskyProjectionBudget ZaremskyAffineEvaluationRank \
ZaremskyProjectionChart ZaremskyOrthogonalCharts ZaremskyProjectionSplitting ZaremskyBinaryDegreeDuality \
ZaremskyMaskProjection ZaremskyShortTwoFlats ZaremskyShortMaskBase ZaremskyShortMaskRanks ZaremskyThirtyTwoMaskRank \
ZaremskyProjectionFlat ZaremskyEighthShortWeights ZaremskyEighthPhysical ZaremskyWalshDual ZaremskyEighthAnnihilator \
ZaremskyCenterMoments ZaremskyCenterObstructions ZaremskyShortMaskSharp ZaremskyLongMaskRanks ZaremskySidonProjection \
ZaremskyFortyTwoMaskRank ZaremskyFinishMaskRanks ZaremskyActiveSupport ZaremskyEvenShell ZaremskyEighthEqualPairs \
ZaremskyEighthGoodPair ZaremskyOutsideTriple ZaremskyEighthSignLaw ZaremskyEighthCondense ZaremskyOutsideRows \
ZaremskyOutsideBounds ZaremskyEighthMiddleExclusion ZaremskyEighthCoveredScalars ZaremskyEighthCoveredMoments \
ZaremskyEighthCoveredGap ZaremskyTwoChecks ZaremskyEvenPairSpan ZaremskyActivePairCoverage ZaremskyNoSaturation \
ZaremskyEighthManyGood ZaremskyEighthFinalCases ZaremskyEighthRankSix ZaremskyEighthResidual \
ZaremskyEighthRankFourCorrection ZaremskyLastObstruction ZaremskyTernarySamples ZaremskyTernaryModel \
ZaremskyTernaryGramRank ZaremskyTernaryBlocks ZaremskyFlatTypeCounts ZaremskyFlatTypeIncidence ZaremskyFlatTypeRange \
ZaremskyTernarySupport ZaremskyTernaryRankBridge ZaremskyFlatPropagation ZaremskyFlatExtras ZaremskyFlatCoordinates \
ZaremskyFlatProfile ZaremskyProfileSound ZaremskyProfileBlocks ZaremskyProfileNormalize ZaremskyProfileCheck \
ZaremskyProfileContradictionCore ZaremskyProfileContradiction ZaremskyUnconditional ZaremskyConjectureFalse ZaremskyDirectRealization ZaremskyDirectRealizationEquiv Zaremsky"
cd "$MATHLIB_DIR"
lake env lean --version
for module in $modules; do
  if [ "${REPLAY_STOP_BEFORE:-}" = "$module" ]; then break; fi
  cp "$(src "$module")" "$build/"
  lake env lean --root="$build" -o "$build/$module.olean" "$build/$module.lean"
done
